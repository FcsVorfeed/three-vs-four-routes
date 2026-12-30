import MatchingBounds
import Coherence
import Questions
import Stability

/- 独立复核增补。只导入原稿公开接口，不改变原定义。
   false 为正，true 为负。T 是三元组的编号，可以有重复内容。 -/
set_option autoImplicit false
namespace Audit14
open EdgeLift Matching

def succStep (i j : Nat) : Prop := j = i + 1
def valid (_ : Unit) (h : Nat → Nat) := Endpoint.Path succStep 0 h
def label (_ : Unit) (_ : Nat → Nat) : Nat := 0

/-- 反例。把唯一轨迹硬标成 0 满足标题的代数式，实际读数 n%2 却不稳定。 -/
theorem assigned_not_stable :
    (∀ x, ∃ h, valid x h) ∧ (∀ x h, valid x h → label x h = 0) ∧
    ¬ ∃ y, Durable.Eventual succStep 0 (fun i => i % 2) y := by
  refine ⟨fun _ => ⟨id,rfl,fun _ => rfl⟩, fun _ _ _ => rfl, ?_⟩
  rintro ⟨y,h⟩
  obtain ⟨N,hN⟩ := h id ⟨rfl,fun _ => rfl⟩
  have even : (2*N)%2 = y := hN (2*N) (by omega)
  have odd : (2*N+1)%2 = y := hN (2*N+1) (by omega)
  omega

section Visible
open Counting
variable {V E : Type} [DecidableEq V] (g : Graph V E)

/-- 分组只记录综合征和可见内位，出口和隐藏内位都不记录。 -/
def observed (seen : E → Bool) (s : Wires E) : (V → Bool) × (E → Bool) :=
  (syndrome g s,fun e => if seen e then s.bit e else false)

/-- 第 69 页需要的方向。任意两个实际出现的组，隐藏补全数相等。 -/
theorem hidden_completions [DecidableEq E] [DecidableEq ((V → Bool) × (E → Bool))]
    (seen : E → Bool) (a b : Wires E) :
    multiplicity (allWires g) (observed g seen) (observed g seen a) =
    multiplicity (allWires g) (observed g seen) (observed g seen b) := by
  apply equal_via (allWires_unique g) (allWires_cover g) _ _ _
    (translate (translate a b)) (twice _)
  intro s
  have bit (x y z : Bool) : y = ((x ^^ y) ^^ z) ↔ x = z := by
    cases x <;> cases y <;> cases z <;> decide
  have masked (p x y z : Bool) :
      (if p then y else false) = (if p then (x ^^ y) ^^ z else false) ↔
      (if p then x else false) = (if p then z else false) := by
    cases p
    · exact Iff.rfl
    · exact bit x y z
  simp only [observed, Prod.mk.injEq,funext_iff,add_syndrome]
  constructor
  · rintro ⟨r,t⟩
    exact ⟨fun v => (bit _ _ _).mp (r v),fun e => (masked _ _ _ _).mp (t e)⟩
  · rintro ⟨r,t⟩
    exact ⟨fun v => (bit _ _ _).mpr (r v),fun e => (masked _ _ _ _).mpr (t e)⟩
end Visible

section Teams
variable {X Y Z T : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
  (I : Instance X Y Z T)

/-- 必须能从左右两类来源线同时读回这份匹配。 -/
def encodes (p : T → Bool) (s : Wires (Wire Z T)) : Prop :=
  ∀ u, s.bit (.left u) = p u ∧ s.bit (.right u) = p u

omit [DecidableEq Z] [DecidableEq T] in
theorem decode_unique {p r : T → Bool} {s : Wires (Wire Z T)}
    (a : encodes p s) (b : encodes r s) : p = r :=
  funext fun u => (a u).1.symm.trans (b u).1

private theorem chain {s t f : Wires (Wire Z T)} {n k : Nat}
    (a : Run I n s t) (b : Run I k t f) : Run I (k+n) s f := by
  induction a with
  | nil => exact b
  | cons m _ ih => exact .cons m (ih b)

omit [DecidableEq T] in
private theorem count_step {A : Type} [DecidableEq A] (t : T) (ts : List T) (z : T → A) (i : A) :
    occurrences (t::ts) z i = occurrences ts z i + (if z t = i then 1 else 0) := by
  simp [occurrences,List.countP_cons]

private theorem toggle {L : Type} [DecidableEq L] (t u : L) (ts : List L)
    (nd : t ∉ ts) (a : Bool) :
    ((if u = t then !a else a) ^^ decide (u ∈ ts)) =
      (a ^^ decide (u ∈ t::ts)) := by
  by_cases e : u = t
  · subst u; simp [nd]
  · simp [e]

omit [DecidableEq X] [DecidableEq Y] in
private theorem ports (t u : T) (s : Wires (Wire Z T)) :
    (pair I s t).bit (.left u) = (if u = t then !(s.bit (.left u)) else s.bit (.left u)) ∧
    (pair I s t).bit (.right u) = (if u = t then !(s.bit (.right u)) else s.bit (.right u)) := by
  by_cases e : u = t <;> simp [pair,pulse,entry,edgeFlip,Endpoint.flip,e]

/-- 剩余工作清单同时记录每条来源线尚须翻转的奇偶。 -/
private structure ToDo (p : T → Bool) (s : Wires (Wire Z T)) (ts : List T) : Prop where
  distinct : ts.Nodup
  left : ∀ u, (s.bit (.left u) ^^ decide (u ∈ ts)) = p u
  right : ∀ u, (s.bit (.right u) ^^ decide (u ∈ ts)) = p u
  x : ∀ i, (Lights I s (.sx i)).toNat = occurrences ts I.x i
  y : ∀ i, (Lights I s (.sy i)).toNat = occurrences ts I.y i
  z : ∀ i b, (s.bit (.fan i b)).toNat + occurrences ts I.z i = 1
  dark : ∀ t, Lights I s (.triple t) = false
  collect : ∀ z, Lights I s (.collect z) = false
  relay : ∀ z b, Lights I s (.relay z b) = false
  sink : Lights I s .sink = false
  via : ∀ u, s.bit (.via u) = false
  output : s.output = false

private theorem finish {p : T → Bool} {s : Wires (Wire Z T)} {ts : List T}
    (a : ToDo I p s ts) :
    ∃ f, Run I (8*ts.length) s f ∧ Stop I f ∧ pin f ∧ f.output = false ∧ encodes p f := by
  induction ts generalizing s with
  | nil =>
    have dark : ∀ v, Lights I s v = false := by
      intro v
      cases v with
      | sx x => simpa [occurrences] using a.x x
      | sy y => simpa [occurrences] using a.y y
      | triple t => exact a.dark t
      | collect z => exact a.collect z
      | relay z b => exact a.relay z b
      | sink => exact a.sink
    refine ⟨s, .nil _, stop_iff.mpr ((Endpoint.halt_iff _ _).mpr dark),
      ⟨a.via,?_⟩, a.output,?_⟩
    · intro z b; simpa [occurrences] using a.z z b
    · intro u; simpa using And.intro (a.left u) (a.right u)
  | cons t ts ih =>
    have hx : Lights I s (.sx (I.x t)) = true := by
      have h := a.x (I.x t)
      rw [count_step, if_pos rfl] at h
      cases e : Lights I s (.sx (I.x t)) <;> simp [e] at h ⊢
    have hy : Lights I s (.sy (I.y t)) = true := by
      have h := a.y (I.y t)
      rw [count_step, if_pos rfl] at h
      cases e : Lights I s (.sy (I.y t)) <;> simp [e] at h ⊢
    have step := pair_run I s t hx hy (a.dark _) (a.collect _) (a.relay _)
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp a.distinct
    have next : ToDo I p (pair I s t) ts := by
      constructor
      · exact nd
      · intro u; rw [(ports I t u s).1,toggle t u ts absent,a.left]
      · intro u; rw [(ports I t u s).2,toggle t u ts absent,a.right]
      · intro i
        have h := a.x i
        rw [count_step] at h
        rw [pair_lights]
        by_cases e : I.x t = i
        · subst i; simp [hx] at h; simp [Endpoint.flip,hx,h]
        · simp [e] at h; simpa [Endpoint.flip, Ne.symm e] using h
      · intro i
        have h := a.y i
        rw [count_step] at h
        rw [pair_lights]
        by_cases e : I.y t = i
        · subst i; simp [hy] at h; simp [Endpoint.flip,hy,h]
        · simp [e] at h; simpa [Endpoint.flip, Ne.symm e] using h
      · intro i b
        have h := a.z i b
        rw [count_step] at h
        rw [pair_fan]
        by_cases e : I.z t = i
        · rw [if_pos e] at h ⊢
          cases val : s.bit (.fan i b) <;> simp [val] at h ⊢ <;> omega
        · simpa [e] using h
      · intro u; rw [pair_lights]; simp [Endpoint.flip,a.dark]
      · intro i; rw [pair_lights]; simp [Endpoint.flip,a.collect]
      · intro i b; rw [pair_lights]; simp [Endpoint.flip,a.relay]
      · rw [pair_lights]; simp [Endpoint.flip,a.sink]
      · intro u; rw [pair_via,a.via]
      · exact a.output
    obtain ⟨f,r,stop,pinF,out,eq⟩ := ih next
    rw [List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨f,chain I step r,stop,pinF,out,eq⟩

/-- 第 51–53 页加强版。先给匹配 p，固定能读回 p 的同一张表，再任取步数。 -/
theorem prescribed_matching {p : T → Bool} (h : Perfect I p) :
    ∃ f, encodes p f ∧ Stop I f ∧ pin f ∧ f.output = false ∧
      ∀ k, Run I k initial f ↔
        8 * I.zs.items.length ≤ k ∧ k ≤ 10 * I.zs.items.length ∧ k % 2 = 0 := by
  have start : ToDo I p initial (I.ts.items.filter p) := by
    constructor
    · exact I.ts.unique.filter p
    · intro u; simp [initial,I.ts.all u]
    · intro u; simp [initial,I.ts.all u]
    · intro i; rw [initial_lights,h.1]; rfl
    · intro i; rw [initial_lights,h.2.1]; rfl
    · intro i b; rw [h.2.2]; rfl
    · intro u; rw [initial_lights]; rfl
    · intro i; rw [initial_lights]; rfl
    · intro i b; rw [initial_lights]; rfl
    · rw [initial_lights]; rfl
    · intro u; rfl
    · rfl
  obtain ⟨f,run,halt,good,out,coded⟩ := finish I start
  rw [perfect_size I p h] at run
  obtain ⟨_,_,interval⟩ := Lengths.terminal_interval run halt
  rw [TimedMatching.initial_cost I] at interval
  have par := ((interval _).mp run).2.2
  refine ⟨f,coded,halt,good,out,fun k => ⟨fun r => ?_, fun v => ?_⟩⟩
  · have lower := MatchingBounds.terminal_lower I r halt good
    have upper := (interval k).mp r
    omega
  · apply (interval k).mpr
    omega
/-- 对同一份匹配，表可先于选灯策略固定。 -/
theorem prescribed_priority {p : T → Bool} (h : Perfect I p) :
    ∃ f, encodes p f ∧ Stop I f ∧ pin f ∧ f.output = false ∧
      ∀ pick, Timed.Priority (graph I) (connected I) inputs pick →
        Timed.Guided (graph I) (connected I) inputs pick (10 * I.zs.items.length) initial f := by
  obtain ⟨f,coded,halt,good,out,validRun⟩ := prescribed_matching I h
  refine ⟨f,coded,halt,good,out,fun pick pr => ?_⟩
  have r := (validRun (8*I.zs.items.length)).mpr (by omega)
  rw [← TimedMatching.initial_cost I]
  exact ((Timed.guided_terminal_iff pr).mp ⟨⟨_,r⟩,halt⟩).1

omit [DecidableEq T] in
private theorem term_bound {A : Type} [DecidableEq A] (d : Catalogue T)
    (pi : T → A) (f : T → Nat) (u : T) : f u ≤ bucket d.items pi f (pi u) := by
  suffices ∀ ts : List T, u ∈ ts → f u ≤ bucket ts pi f (pi u) from this d.items (d.all _)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro h
    change f u ≤ (if pi t = pi u then f t else 0) + bucket ts pi f (pi u)
    rcases List.mem_cons.mp h with h|h
    · subst t; simp
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem tight_counts {A : Type} [DecidableEq A] (d : Catalogue T)
    (pi : T → A) (f : T → Nat) (p : T → Bool)
    (lo : ∀ t, (p t).toNat ≤ f t)
    (hi : ∀ a, bucket d.items pi f a ≤ 1)
    (full : ∀ a, occurrences (d.items.filter p) pi a = 1) (u : T) :
    f u = (p u).toNat := by
  let gap := f u - (p u).toNat
  have aux (ts : List T) :
      occurrences (ts.filter p) pi (pi u) + (if u ∈ ts then gap else 0) ≤ bucket ts pi f (pi u) := by
    induction ts with
    | nil => simp [occurrences,bucket,totalOn]
    | cons t ts ih =>
      have occ : occurrences ((t::ts).filter p) pi (pi u) =
          occurrences (ts.filter p) pi (pi u) + (if pi t = pi u then (p t).toNat else 0) := by
        cases e : p t <;> simp [e,count_step]
      rw [occ]
      change _ ≤ (if pi t = pi u then f t else 0) + bucket ts pi f (pi u)
      by_cases e : u = t
      · subst t
        simp only [if_true,List.mem_cons_self]
        have := lo u
        unfold gap at *
        split at ih <;> omega
      · simp only [List.mem_cons,e,false_or]
        have := lo t
        by_cases i : pi t = pi u
        · rw [if_pos i,if_pos i]; omega
        · rw [if_neg i,if_neg i]; omega
  have h := aux d.items
  rw [if_pos (d.all u), full] at h
  have := hi (pi u)
  have := lo u
  unfold gap at h
  omega

/-- 反向甚至无须停机。任何合格前缀的两类来源位都给出同一份完美匹配。 -/
theorem decode_reachable {n : Nat} {s : Wires (Wire Z T)}
    (r : Run I n initial s) (ok : pin s) : ∃ p, Perfect I p ∧ encodes p s := by
  obtain ⟨k,h⟩ := ledger I r
  have b := pinned_budget I k h ok
  have perfect := budget_matching I _ b
  let c := usage k
  let p := chosen c
  have low (u : T) : (p u).toNat ≤ c.left u ∧ (p u).toNat ≤ c.right u := by
    have l : c.left u ≤ 1 := Nat.le_trans (term_bound I.ts I.x c.left u) (b.xLimit _)
    have w : c.right u ≤ 1 := Nat.le_trans (term_bound I.ts I.y c.right u) (b.yLimit _)
    have v : c.via u ≤ c.left u + c.right u := b.supply u
    by_cases sel : c.via u = 2 <;> simp [p,chosen,sel] <;> omega
  refine ⟨p,perfect,fun u => ?_⟩
  have l : k (.left u) = (p u).toNat :=
    tight_counts I.ts I.x c.left p (fun t => (low t).1) b.xLimit perfect.1 u
  have w : k (.right u) = (p u).toNat :=
    tight_counts I.ts I.y c.right p (fun t => (low t).2) b.yLimit perfect.2.1 u
  have a := h.parity (.left u)
  have d := h.parity (.right u)
  rw [l] at a
  rw [w] at d
  cases v : p u <;> simp [v] at a d ⊢ <;> exact ⟨a,d⟩

/-- 每个可达前缀，中继灯恰为其上下两线的异或。对比原稿
    MatchingBounds 的内部引理。此处直接对可达运行归纳。 -/
private theorem relay_balance {s f : Wires (Wire Z T)} {n : Nat} (r : Run I n s f)
    (z : Z) (b : Bool)
    (start : Lights I s (.relay z b) = (s.bit (.fan z b) ^^ s.bit (.tail z b))) :
    Lights I f (.relay z b) = (f.bit (.fan z b) ^^ f.bit (.tail z b)) := by
  induction r with
  | nil => exact start
  | @cons s t f n step _ ih =>
    apply ih
    cases step with
    | @inner e v w _ _ _ =>
      rw [edge_lights]
      cases e with
      | left _ | right _ | via _ => simp [dest,source,edgeFlip,Endpoint.flip,start]
      | fan z' b' | tail z' b' =>
        by_cases eq : z = z'
        · subst z'; cases b <;> cases b' <;> simp [dest,source,edgeFlip,Endpoint.flip,start]
        · simp [dest,source,edgeFlip,Endpoint.flip,eq,start]
    | emit _ =>
      have e : Lights I (outputFlip s) = Endpoint.flip (graph I).port (Lights I s) :=
        congrArg Endpoint.State.bad (view_output (graph I) inputs s)
      rw [e]
      change Endpoint.flip Node.sink (Lights I s) (.relay z b) = _
      simpa [Endpoint.flip,outputFlip] using start

private theorem tail_bit {n : Nat} {s : Wires (Wire Z T)}
    (r : Run I n initial s) (halt : Stop I s) (ok : pin s) (z : Z) (b : Bool) :
    s.bit (.tail z b) = true := by
  have light := relay_balance I r z b (by rw [initial_lights]; rfl)
  have off : ∀ v, Lights I s v = false := (Endpoint.halt_iff _ _).mp (stop_iff.mp halt)
  rw [off,ok.2] at light
  cases e : s.bit (.tail z b) <;> simp [e] at light ⊢

/-- 合格停机表中编码同一匹配的两张完整表相等。只要求前缀则不作这个断言。 -/
theorem terminal_unique {s t : Wires (Wire Z T)} {m n : Nat} {p : T → Bool}
    (rs : Run I m initial s) (hs : Stop I s) (gs : pin s) (es : encodes p s)
    (rt : Run I n initial t) (ht : Stop I t) (gt : pin t) (et : encodes p t) : s = t := by
  have out : s.output = t.output := (edge_endpoint rs hs).2.trans (edge_endpoint rt ht).2.symm
  have bits : s.bit = t.bit := by
    funext e
    cases e with
    | left u => exact (es u).1.trans (et u).1.symm
    | right u => exact (es u).2.trans (et u).2.symm
    | via u => rw [gs.1,gt.1]
    | fan z b => rw [gs.2,gt.2]
    | tail z b => rw [tail_bit I rs hs gs, tail_bit I rt ht gt]
  cases s; cases t; simp_all

end Teams

#print encodes
#print observed
#check Questions.title_iff
#check MatchingBounds.same_terminal_exact
#check prescribed_matching
#check hidden_completions
#print axioms assigned_not_stable
#print axioms decode_unique
#print axioms prescribed_matching
#check prescribed_priority
#check decode_reachable
#print axioms prescribed_priority
#print axioms decode_reachable
#check terminal_unique
#print axioms terminal_unique
#print axioms hidden_completions
end Audit14
