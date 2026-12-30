import ReachCoh

/- 辅助记录层的差集合等价。任意输入两线掩码，包含零差。
   仅证明记录模型，不在此构造物理图或验证复杂性归约。 -/
set_option autoImplicit false
namespace ExactMask
open ReachCoh
variable {I V : Type} [DecidableEq V]

abbrev Mask (I : Type) := Edge I → Bool × Bool
def double (d : Edge I → Bool) : Mask I := fun e => (d e,d e)
def diff (a b : Mask I) : Mask I :=
  fun e => ((a e).1 ^^ (b e).1, (a e).2 ^^ (b e).2)

def Realizes (G : PairedGraph I V) (m : Mask I) : Prop :=
  ∃ p q x y, valid p x ∧ valid q y ∧ hidden G p x = hidden G q y ∧
      diff (obs p x) (obs q y) = m

def Admissible (G : PairedGraph I V) (d : Edge I → Bool) : Prop :=
  thin d ∧ boundary G.es G.ends d = (fun _ => false)

theorem injective {a b : Edge I → Bool} (h : double a = double b) : a = b := by
  funext e
  exact congrArg Prod.fst (congrFun h e)

theorem both_flip {p : I → Bool} {x y : Edge I → Bool} (vx : valid p x) (vy : valid p y) :
    diff (obs p x) (obs p y) = double (plus x y) := by
  funext e
  have ax := vx e
  have ay := vy e
  unfold diff obs double plus
  cases ha : active p e <;> cases hx : x e <;> cases hy : y e <;>
    simp [ha,hx,hy] at ax ay ⊢

theorem exact_iff (G : PairedGraph I V) (m : Mask I) :
    Realizes G m ↔ ∃ d, Admissible G d ∧ double d = m := by
  constructor
  · rintro ⟨p,q,x,y,vx,vy,h,hm⟩
    obtain ⟨rfl,hs⟩ := Prod.mk.inj h
    exact ⟨plus x y,
      ⟨(extend_iff _).mpr ⟨p,add_valid vx vy⟩,(arrival_iff G.es G.ends vx vy).mp hs⟩,
      (both_flip vx vy).symm.trans hm⟩
  · rintro ⟨d,⟨ht,hb⟩,rfl⟩
    obtain ⟨p,v⟩ := (extend_iff d).mp ht
    have emp : valid p (fun _ => false) := by intro e; simp
    have add0 : plus d (fun _ => false) = d := by funext e; simp [plus]
    refine ⟨p,p,d,_,v,emp,Prod.ext rfl ((arrival_iff G.es G.ends v emp).mpr ?_),?_⟩
    · rw [add0,hb]
    · rw [both_flip v emp,add0]

theorem one_side_impossible (G : PairedGraph I V) (m : Mask I) (e : Edge I)
    (bad : (m e).1 ≠ (m e).2) : ¬ Realizes G m := by
  intro h
  obtain ⟨d,_,rfl⟩ := (exact_iff G m).mp h
  exact bad rfl

end ExactMask
