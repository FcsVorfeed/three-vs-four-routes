const fs=require('node:fs'),p=require('node:path'),{pathToFileURL}=require('node:url')
const root=p.resolve(__dirname,'..')
const md=require('markdown-it')({html:false,linkify:false})
const ka=require.resolve('katex')
const katex=require(ka),dist=p.dirname(ka)
const {chromium}=require('playwright')
const title='三条路线与四条路线的复杂度分界'
const file=ext=>p.join(root,title+'.'+ext)
const parts=fs.readFileSync(file('md'),'utf8').trim().split(/\r?\n---\s*\r?\n/)
const titles=parts.map(x=>x.trim().split(/\r?\n/)[0].replace(/^#+\s*/,''))
const kcss=fs.readFileSync(p.join(dist,'katex.min.css'),'utf8').replace(/url\(fonts\/(.*?\.woff2)\) format\("woff2"\)[^;}]+/g,(_,name)=>'url(data:font/woff2;base64,'+fs.readFileSync(p.join(dist,'fonts',name)).toString('base64')+') format("woff2")')
const license=fs.readFileSync(p.join(dist,'..','LICENSE'),'utf8')
const css=fs.readFileSync(p.join(__dirname,'研究稿.css'),'utf8')
const labels='研究问题 模型与路径 六点例子 指定区外值 指定差 最少配对数 三路覆盖 多灯精确式 四层接线 交换接头 固定梯段 公式配对 保持解数 平面限制 两态开关 置换网络 锁定控制位 异色路径与圈 最接近的先例 形式化范围 复算与问题 树宽与计数 开关数下界 文献与依据 补充文献'.split(' ')
if(parts.length!==labels.length)throw Error('实际分节数 '+parts.length)
const pad=i=>String(i).padStart(2,'0')
let formulas=0
const body=parts.map((s,i)=>{
  const ff=[]
  let html=md.render(s.replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+?)\$/g,(_,block,inline)=>{
    ff.push(katex.renderToString((block||inline).trim(),{throwOnError:true,displayMode:!!block,output:'html',strict:'error'}))
    return 'MATHX'+(ff.length-1)+'END'
  })).replace(/MATHX(\d+)END/g,(_,j)=>ff[+j])
  formulas+=ff.length
  html=html.replace(/src="([^"]+\.svg)"/g,(_,src)=>'src="data:image/svg+xml;base64,'+fs.readFileSync(p.join(root,decodeURIComponent(src))).toString('base64')+'"')
  if(html.includes('**')||html.includes('$$'))throw Error('标记残留 '+(i+1))
  const group=i===0?'研究论文':i<8?'模型与可达性':i<14?'四路与计数':i<17?'固定接头':i<21?'文献与证据':i<23?'补充证明':'参考文献'
  return '<article id="s'+(i+1)+'" class="'+(i>=23?'refs':'')+'"><header><b>图论与计算复杂性　 /　 '+group+'</b><span>'+labels[i]+'</span></header><main>'+html+'</main><footer><a href="#s1">'+title+'　 ·　 ver1.0</a><span>2026.12.30　　　 <b>'+pad(i+1)+'</b>　 /　'+parts.length+'</span></footer></article>'
}).join('\n')
const nav='<nav><strong>目录</strong>'+labels.map((t,i)=>'<a href="#s'+(i+1)+'">'+pad(i+1)+'　'+t+'</a>').join('')+'</nav>'
const doc='<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>'+title+'</title><!-- KaTeX '+license+' --><style>'+kcss+'\n'+css+'</style></head><body>'+nav+body+'</body></html>'
fs.writeFileSync(file('html'),doc)
fs.writeFileSync(p.join(__dirname,'titles.json'),JSON.stringify(titles))
;(async()=>{
 const edge=process.env.EDGE_PATH||'C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe'
 const browser=await chromium.launch({...(fs.existsSync(edge)?{executablePath:edge}:{}),headless:true})
 try{
  const pg=await browser.newPage({offline:true,viewport:{width:1200,height:1250}})
  await pg.emulateMedia({media:'print'})
  await pg.goto(pathToFileURL(file('html')).href)
  const [stats,fmt]=await pg.evaluate(async()=>{
    await document.fonts.ready
    if(document.images.length!==4||[...document.images].some(x=>x.naturalWidth===0))throw Error('图形缺失')
    const a=[],rect=x=>x.getBoundingClientRect()
    let styles=''
    for(const el of document.querySelectorAll('article')){
      const main=el.querySelector('main'),space=rect(el.querySelector('footer')).top-rect(main).top-9
      let px=16.6,lh=1.80
      for(;px>12.5;px-=.1){
        main.style.fontSize=px.toFixed(1)+'px';main.style.lineHeight=lh.toFixed(3)
        if(rect(main).height<=space)break
        lh=Math.max(1.49,lh-.013)
      }
      const drift=Math.max(...[...main.querySelectorAll('table,p,.katex-display>.katex,.katex .base,td,img')].map(x=>Math.max(rect(x).right-rect(main).right,rect(main).left-rect(x).left)))
      styles+='#'+el.id+' main{font-size:'+px.toFixed(1)+'px;line-height:'+lh.toFixed(3)+'}\n'
      a.push([el.id,px.toFixed(1),Math.round(space-rect(main).height),Math.round(drift)])
    }
    return [a,styles]
  })
  console.log('公式数',formulas,'页号、字号、剩余高度、水平溢出（px）',JSON.stringify(stats))
  if(stats.some(s=>s[2]<0||s[3]>2))throw Error('排版溢出')
  fs.writeFileSync(file('html'),doc.replace('</style>','@media print{'+fmt+'}</style>'))
  await pg.pdf({path:p.join(__dirname,'排印.pdf'),preferCSSPageSize:true,printBackground:true,tagged:true})
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

