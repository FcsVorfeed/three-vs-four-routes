"""补 PDF 书签、元数据，逐页比对正文汉字、标题、版心、链接及边界。"""
import re,json,sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parent
import pymupdf as pdf
titles=json.loads((here/'titles.json').read_text(encoding='utf8'))
name=titles[0]
doc=pdf.open(here/'排印.pdf')
assert len(doc)==len(titles)
doc.set_metadata(dict(title=name,subject='区域外相同的两个停机终局 · 研究稿 ver1.0',
                      keywords='异色圈, 路径覆盖, #P, 树宽, 保持解数归约',creator='Markdown, KaTeX, Chromium'))
doc.set_toc([[1,t,i+1] for i,t in enumerate(titles)])
for pg in doc:
    for link in pg.get_links():
        if link['kind']==4:
            doc.xref_set_key(link['xref'],'A','<</S /GoTo /D ['+str(doc.page_xref(0))+' 0 R /Fit]>>')
            doc.xref_set_key(link['xref'],'Dest','null')
out=root/(name+'.pdf')
doc.save(out,garbage=4,deflate=True)
doc.close()
parts=re.split(r'\n---\s*\n',(root/(name+'.md')).read_text(encoding='utf8').strip())
d=pdf.open(out)
assert len(parts)==len(d.get_toc())==len(d)
def cn(s):return ''.join(re.findall('[\u4e00-\u9fff]',s))
urls=set()
for i,(t,part,pg) in enumerate(zip(titles,parts,d)):
    s=pg.get_text()
    assert 'MATHX' not in s and '�' not in s and '**' not in s
    assert ''.join(t.split()) in ''.join(s.split()), (i,t)
    assert f'{i+1:02d}/'+str(len(d)) in ''.join(s.split()),(i,s[-70:])
    # 行末标点及拉丁字母不参与此项核对。去掉图的替代文本。
    want=cn(re.sub(r'!\[.*?\]\(.*?\)','',part))
    actual=cn(s)
    j=0
    for c in actual:
        if j<len(want) and c==want[j]:j+=1
    if j!=len(want):raise AssertionError((i+1,want[max(j-12,0):j+20]))
    for l in pg.get_links():
        if l.get('uri'):
            assert l['uri'].startswith('https://'),l
            urls.add(l['uri'])
        else:assert l['kind'] in [1,4],l
    for a,b,c,e,*_ in pg.get_text('blocks'):
        assert 0<=a<c<=pg.rect.width+1 and 0<=b<e<=pg.rect.height+1,(i+1,a,b,c,e)
    if '--preview' in sys.argv and i+1 in (1,3,5,7,10,14,16,17,19,22,23,24,25):
        pg.get_pixmap(matrix=pdf.Matrix(1.1,1.1)).save(here/f'page{i+1}.png')
    print('页',i+1,'中文',j,'链接',len(pg.get_links()),'通过')
src=set(re.findall(r'\]\((https://[^)]+)\)',(root/(name+'.md')).read_text('utf8')))
assert src==urls,(src-urls,urls-src)
print('PDF',len(d),'页及书签，外部链接去重',len(urls),'字节',out.stat().st_size,'OK')

