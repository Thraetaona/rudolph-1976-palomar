module

public import Frontier.RudolphSeamOrbit.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamOrbit
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphWedge Frontier.RudolphZHolonomy Frontier.RudolphTransport
  Frontier.RudolphHandleAverage
variable {N g p M s : ℕ} [Fact p.Prime] {D : Forest N}
  {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup C] [Module (ZMod p) C] {x : X}
  {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}

theorem coprime : Coprime_Stmt := by
  intro G _ l n m a b z ker cop ea eb ha hb w
  let v := n.gcdA m • a + n.gcdB m • b
  have one : l v = 1 := by
    have e := Nat.gcd_eq_gcd_ab n m
    rw [cop.gcd_eq_one,Nat.cast_one] at e
    unfold v
    rw [map_add,map_zsmul,map_zsmul,ea,eb,zsmul_eq_mul,zsmul_eq_mul]
    simpa only [Int.cast_id,mul_comm] using e.symm
  have lv : AddCommute v z := (ha.zsmul_left _).add_left (hb.zsmul_left _)
  have fixed := ker (w - l w • v) (by
    rw [map_sub,map_zsmul,one,zsmul_eq_mul,Int.cast_id,mul_one,sub_self])
  simpa only [sub_add_cancel] using fixed.add_left (lv.zsmul_left (l w))

variable (H : Refinement deg t Z (action deg T) (action deg U) α B)

def central : let _ := H.add; C →+ H.group := by
  intro _
  refine AddMonoidHom.mk' (fun z => (H.e.symm (0,z)).val) ?_
  intro x y
  change (H.e.symm (0,x+y)).val = (H.e.symm (0,x) + H.e.symm (0,y)).val
  apply congrArg Subtype.val
  apply H.e.injective
  rw [H.e.apply_symm_apply,H.multiply,H.e.apply_symm_apply,H.e.apply_symm_apply]
  simp [law]

theorem central_inj : let _ := H.add; Function.Injective (central H) := by
  intro _ u v eq
  exact congrArg Prod.snd (H.e.symm.injective (Subtype.ext eq))

theorem kernel :
    let _ := H.add
    ∀ (z : C) w, H.l w = 0 → AddCommute w (central H z) := by
  intro _ z w hw
  let a : H.l.ker := ⟨w,hw⟩
  have e : a + H.e.symm (0,z) = H.e.symm (0,z) + a := by
    apply H.e.injective
    rw [H.multiply,H.multiply,H.e.apply_symm_apply]
    simp [law,add_comm]
  exact congrArg Subtype.val e

theorem turn (one : deg t = 1) :
    let _ := H.add
    ∀ z, H.π t + central H z = central H (U z) + H.π t := by
  intro _ z
  obtain ⟨q,hq⟩ := H.onto (central H z)
  have eq0 : deg q = 0 := (H.over q).symm.trans
    ((congrArg H.l hq).trans (H.e.symm (0,z)).property)
  have eq1 : deg (t+q-t) = 0 := by rw [map_sub,map_add,eq0,add_zero,sub_self]
  have e := H.turn q eq0 eq1
  dsimp only at e
  rw [show (⟨H.π q,(H.over _).trans eq0⟩ : H.l.ker) = H.e.symm (0,z) from
    Subtype.ext hq,H.e.apply_symm_apply] at e
  simp only [action,one,zpow_one,map_zero] at e
  have move : H.π (t+q-t) = central H (U z) :=
    congrArg Subtype.val (H.e.symm_apply_eq.mpr e.symm).symm
  rw [map_sub,map_add,hq] at move
  exact sub_eq_iff_eq_add.mp move

theorem fixed : Fixed_Stmt := by
  intro p M _ X E C _ _ _ _ _ x Z deg t T U α B H _ one per d cop z y info
  have powers (n : ℕ) : n • H.π t + y = central H ((U^n) z) + n • H.π t := by
    induction n with
    | zero =>
      rw [zero_smul,zero_add,pow_zero,add_zero]
      rfl
    | succ n ih =>
      rw [succ_nsmul',add_assoc,ih,← add_assoc,turn H one,pow_succ',LinearEquiv.mul_apply,
        add_assoc]
  have more : AddCommute (M • H.π t) y := by
    have eq := powers M
    rw [per] at eq
    exact eq
  obtain ⟨q,hq,hq'⟩ := info
  have all := coprime H.l (kernel H z) cop ((H.over _).trans hq)
    (show H.l (M • H.π t) = (M:ℤ) from by rw [map_nsmul,H.over,one,nsmul_eq_mul,mul_one]) hq' more
  refine ⟨central_inj H (add_right_cancel ((turn H one z).symm.trans (all (H.π t)).eq)),all⟩

theorem contents {Q F : Type} [AddGroup Q] [AddCommGroup F] {node : Fin g → Fin N}
    {w : Fin g × Bool → Q} {d : Q →+ ℤ} {i : Fin N} (L : Annuli D node d w i)
    (f : Fin g → F) :
    ∑ j, ((L.pieces j).map f).sum =
      ∑ a, if D.Below i (node a) then f a else 0 := by
  have counted (l : List (Fin g)) :
      (l.map f).sum = ∑ a, l.count a • f a := by
    rw [Finset.sum_list_map_count]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ absent
    rw [List.count_eq_zero_of_not_mem (by simpa using absent),zero_smul]
  simp only [counted]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_smul,L.partition]
  split <;> simp

theorem orbit : Orbit_Stmt := by
  intro N g p M s _ D X E _ _ _ x Z deg t T α C U B H _ one um read node walk i L zero pos cop
  let f (a : Fin g) := avg T M s (α (walk (a,true))) (α (walk (a,false)))
  have numbers (j) : ∃ z : C, H.π (L.seam j) = central H z ∧
      ((L.pieces j).map f).sum = -z.val := by
    have good : based deg (records walk (L.pieces j)) := by
      rintro y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      exact ⟨zero _,zero _⟩
    obtain ⟨e,first,second⟩ := read _ good
    let v := (⟨H.π (word (records walk (L.pieces j))),(H.over _).trans e⟩ : H.l.ker)
    let y := (H.e v).2
    have key : H.e v = (0,y) := Prod.ext first rfl
    refine ⟨-y,?_,?_⟩
    · have eq : H.π (word (records walk (L.pieces j))) = central H y :=
        congrArg Subtype.val (H.e.symm_apply_eq.mpr key.symm).symm
      rw [L.polygon,map_neg] at eq
      rw [map_neg,← eq,neg_neg]
    · change _ = - -y.val
      rw [neg_neg]
      apply Eq.trans _ second.symm
      simp only [ab,records,List.map_map]
      rfl
  let j : Fin (D.copies i) := ⟨0,pos⟩
  obtain ⟨z,hz,_⟩ := numbers j
  obtain ⟨q,hq,cq⟩ := L.returnPath j
  have comm : AddCommute (H.π q) (central H z) := by
    rw [← hz]
    exact (map_add H.π _ _).symm.trans ((congrArg H.π cq.eq).trans (map_add H.π _ _))
  obtain ⟨stable,all⟩ := fixed H one um _ cop z ⟨q,hq,comm⟩
  have same (l) : H.π (L.seam l) = central H z := by
    obtain ⟨u,hu⟩ := L.move j l
    have e := congrArg H.π hu
    rw [map_add,map_add,hz] at e
    exact add_right_cancel (e.symm.trans (all (H.π u)).eq)
  refine ⟨z,stable,all,same,?_⟩
  have copies (l) : ((L.pieces l).map f).sum = -z.val := by
    obtain ⟨y,hy,out⟩ := numbers l
    exact (central_inj H (hy.symm.trans (same l))) ▸ out
  change (∑ a, if D.Below i (node a) then f a else 0) = _
  rw [← contents L f]
  simp only [copies,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_neg]

end
end Frontier.RudolphSeamOrbit
