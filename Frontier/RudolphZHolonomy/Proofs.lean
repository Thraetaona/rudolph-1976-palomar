module

public import Frontier.RudolphZHolonomy.Statements
public import Frontier.RudolphXChains.Proofs
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZHolonomy
open Frontier.RudolphLift Frontier.RudolphXChains

variable {P A V : Type} [AddGroup P] [AddCommGroup A] [AddCommGroup V]

private lemma handles (deg : P →+ ℤ) (a : P → A) (b : P → V) (B : A →+ A →+ V)
    (law : ∀ g h, deg g = 0 → deg h = 0 →
      a (g+h) = a g + a h ∧ b (g+h) = b g + b h + B (a g) (a h))
    (l : List (P × P)) (h : based deg l) :
    deg (word l) = 0 ∧ a (word l) = 0 ∧ b (word l) = wedges B (ab a l) := by
  induction l with
  | nil =>
    obtain ⟨ha,hb⟩ := law 0 0 (map_zero _) (map_zero _)
    rw [add_zero] at ha hb
    have az : a 0 = 0 := add_left_cancel (ha.symm.trans (add_zero _).symm)
    simp only [az,map_zero,add_zero] at hb
    exact ⟨map_zero _,az,add_left_cancel (hb.symm.trans (add_zero _).symm)⟩
  | cons z l ih =>
    rcases z with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := h (x,y) List.mem_cons_self
    obtain ⟨d,al,bl⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    let c := x+y-(y+x)
    have dc : deg c = 0 := by
      simp only [c,map_sub,map_add,hx,hy,add_zero,sub_self]
    have dyx : deg (y+x) = 0 := by rw [map_add,hy,hx,add_zero]
    obtain ⟨ca,cb⟩ := law c (y+x) dc dyx
    have e : c + (y+x) = x+y := sub_add_cancel _ _
    rw [e,(law x y hx hy).1,(law y x hy hx).1,add_comm (a x)] at ca
    have ac : a c = 0 := add_right_cancel (ca.symm.trans (zero_add _).symm)
    rw [e,(law x y hx hy).2,(law y x hy hx).2,ac,map_zero,AddMonoidHom.zero_apply,add_zero] at cb
    have bc : b c = B (a x) (a y) - B (a y) (a x) := by
      rw [eq_sub_iff_add_eq.mpr cb.symm]
      abel
    obtain ⟨aa,bb⟩ := law c (word l) dc d
    rw [ac,al,add_zero] at aa
    rw [ac,map_zero,AddMonoidHom.zero_apply,add_zero,bc,bl] at bb
    exact ⟨(map_add deg c (word l)).trans (by rw [dc,d,add_zero]),aa,bb⟩

theorem deck : Deck_Stmt := by
  intro G I J K E C _ _ _ X deg t R U δ n a B ch fil half onto span
  obtain ⟨b,⟨pb,law,eqv⟩,_⟩ := central X deg t R U δ n a B ch fil half
  refine ⟨b,pb.1,law,eqv,?_,handles deg a b B law⟩
  intro u v
  obtain ⟨x,hx,ax⟩ := onto u
  obtain ⟨l,hl⟩ := span (v-b x)
  have realize (s : List (E × E)) : ∃ w, based deg w ∧ ab a w = s := by
    induction s with
    | nil => exact ⟨[],by simp [based],rfl⟩
    | cons z s ih =>
      obtain ⟨w,hw,ew⟩ := ih
      obtain ⟨g,hg,ag⟩ := onto z.1
      obtain ⟨k,hk,ak⟩ := onto z.2
      refine ⟨(g,k)::w,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact ⟨hg,hk⟩
        exact hw p hp
      · change (a g,a k) :: ab a w = _
        rw [ag,ak,ew]
  obtain ⟨w,hw,ew⟩ := realize l
  obtain ⟨d,aw,bw⟩ := handles deg a b B law w hw
  obtain ⟨aa,bb⟩ := law x (word w) hx d
  rw [ax,aw,add_zero] at aa
  rw [aw,map_zero,add_zero,bw,ew,hl] at bb
  exact ⟨x + word w,by rw [map_add,hx,d,add_zero],aa,by rw [bb]; abel⟩

theorem average : Average_Stmt := by
  intro k W I _ _ _ _ τ s u hs per trans i
  let f (a : I) (j : ℕ) := u ((τ ^ j) a)
  let z (a : I) := ∑ j ∈ Finset.range s, f a j
  have step (a : I) : z (τ a) = z a := by
    have e (j : ℕ) : f (τ a) j = f a (j+1) := by
      unfold f
      rw [pow_succ]
      rfl
    have endpt : f a s = f a 0 := by simp [f,per]
    apply add_right_cancel (b := f a 0)
    unfold z
    simp only [e]
    rw [← Finset.sum_range_succ',Finset.sum_range_succ,endpt]
  have constant (a : I) : z a = z i := by
    obtain ⟨m,rfl⟩ := trans i a
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,step,ih]
  have all : ∑ a, z a = s • ∑ a, u a := by
    unfold z
    rw [Finset.sum_comm]
    have e (j : ℕ) : ∑ a, f a j = ∑ a, u a := Equiv.sum_comp (τ ^ j) u
    simp only [e,Finset.sum_const,Finset.card_range]
  simp only [constant,Finset.sum_const,Finset.card_univ] at all
  change (Fintype.card I : k) • ((s:k)⁻¹ • z i) = _
  rw [smul_comm, Nat.cast_smul_eq_nsmul, all,← Nat.cast_smul_eq_nsmul k,smul_smul,
    inv_mul_cancel₀ hs,one_smul]

theorem collar : Collar_Stmt := by
  intro G F _ ℓ M s a U lift l dvd exp init changePath y
  have zero : crossings M l = 0 := by
    clear changePath
    obtain ⟨n,rfl⟩ := dvd
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨g,z,w⟩
      have kill : (((ℓ*n:ℕ):ℤ)*w) • z = 0 := by
        rw [Nat.cast_mul,mul_assoc,mul_comm (ℓ:ℤ),mul_smul,natCast_zsmul,exp,smul_zero]
      rw [crossings,kill,add_zero,sub_self,ih,zero_add]
  obtain ⟨g,rfl⟩ := lift.surjective y
  rw [changePath,init,zero,add_zero]

end Frontier.RudolphZHolonomy
