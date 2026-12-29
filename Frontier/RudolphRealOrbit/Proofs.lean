module

public import Frontier.RudolphRealOrbit.Statements
public import Frontier.RudolphInteger.Proofs
public import Frontier.RudolphOrbitSpan.Proofs
public import Frontier.RudolphLaurentDual.Proofs
public import Frontier.RudolphResidue.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphRealOrbit
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphInteger
  Frontier.RudolphOrbitSpan Frontier.RudolphCircle Frontier.RudolphCyclicRank
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}
    (h : Regular π W) (a : G)

def move (n : ℤ) : C(W.TotalSpace,W.TotalSpace) := ⟨deck W (n • a),h.acts _⟩
def op (n : ℤ) : Module.End ℤ (C₂ W.TotalSpace) := (push₂ (move h a n)).toIntLinearMap

theorem action_zero (v : C₂ W.TotalSpace) : op h a 0 v = v := by
  suffices push₂ (move h a 0) = AddMonoidHom.id _ from DFunLike.congr_fun this v
  apply FreeAddCommGroup.lift_ext
  intro u
  change FreeAddCommGroup.of ((move h a 0).comp u) = FreeAddCommGroup.of u
  apply congrArg FreeAddCommGroup.of
  apply ContinuousMap.ext
  intro y
  change deck W ((0:ℤ) • a) (u y) = u y
  rw [zero_zsmul]
  rcases u y with ⟨x,g⟩
  change G at g
  exact congrArg (fun r : G => (⟨x,r⟩ : W.TotalSpace)) (zero_add g)

theorem action_mul (n m : ℤ) (v : C₂ W.TotalSpace) :
    op h a n (op h a m v) = op h a (n+m) v := by
  suffices (push₂ (move h a n)).comp (push₂ (move h a m)) = push₂ (move h a (n+m)) from
    DFunLike.congr_fun this v
  apply FreeAddCommGroup.lift_ext
  intro u
  simp only [AddMonoidHom.comp_apply,push₂]
  apply congrArg FreeAddCommGroup.of
  apply ContinuousMap.ext
  intro y
  change deck W (n • a) (deck W (m • a) (u y)) = deck W ((n+m) • a) (u y)
  rw [add_zsmul]
  rcases u y with ⟨x,g⟩
  change G at g
  exact congrArg (fun r : G => (⟨x,r⟩ : W.TotalSpace)) (add_assoc (n • a) (m • a) g).symm

theorem stable (n : ℤ) (c : C₂ W.TotalSpace) (hc : c ∈ Z W.TotalSpace) :
    op h a n c ∈ Z W.TotalSpace := by
  change boundary2 (push₂ _ c) = 0
  rw [natural₂,show boundary2 c = 0 from hc,map_zero]

def turnZ (n : ℤ) : Z W.TotalSpace →+ Z W.TotalSpace :=
  ((push₂ (move h a n)).comp (Z _).subtype).codRestrict _
    (fun c => stable h a n c.val c.property)

def turnD (n : ℤ) : D W.TotalSpace →+ D W.TotalSpace :=
  QuotientAddGroup.lift (B _) ((cl _).comp (turnZ h a n)) (by
    rintro c ⟨w,hw⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨push₃ (move h a n) w,(natural₃ _ w).trans (congrArg (push₂ _) hw)⟩)

theorem integer : Integer_Stmt := by
  intro X G _ _ _ x π W h l _ a ha H
  obtain ⟨s,fs,reps⟩ := H
  obtain ⟨t,ft,ht⟩ := lifts h l a ha s fs
  let L := Z W.TotalSpace
  let q := cl W.TotalSpace
  let A := FreeAddCommGroup.of '' t
  obtain ⟨S,fin,sub,span⟩ := seeds (op h a) (action_zero h a) (action_mul h a)
    L.toIntSubmodule (stable h a) A (ft.image _)
  let _ : Finite S := fin
  let v (i : S) : L := ⟨i.val,sub i.property⟩
  refine ⟨turnD h a,?_,?_,fun n u => ⟨turnZ h a n u,rfl,rfl⟩,
    Set.range (fun i => q (v i)),Set.finite_range _,?_⟩
  · intro c
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (B _) c
    exact congrArg q (show turnZ h a 0 w = w from Subtype.ext (action_zero _ _ _))
  · intro n m c
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (B _) c
    exact congrArg q (show turnZ h a n (turnZ h a m w) = turnZ h a (n+m) w from
      Subtype.ext (action_mul _ _ _ _ _))
  let P := AddSubgroup.closure {c | ∃ i ∈ Set.range (fun j => q (v j)), ∃ n : ℤ, c = turnD h a n i}
  have inside : AddSubgroup.closure (orbit (op h a) S) ≤ (P.comap q).map L.subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨b,hb,n,rfl⟩
    let i : S := ⟨b,hb⟩
    exact ⟨turnZ h a n (v i),AddSubgroup.subset_closure ⟨_,⟨i,rfl⟩,n,rfl⟩,rfl⟩
  apply top_unique
  intro c _
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (B _) c
  obtain ⟨w,hw⟩ := reps z.val z.property
  let b := z.val - boundary3 w
  have hb : b ∈ L := by
    change boundary2 b = 0
    rw [show b = z.val - boundary3 w from rfl,map_sub,
      show boundary2 z.val = 0 from z.property,zero₂,sub_zero]
  have hm : b ∈ Submodule.span ℤ (orbit (op h a) A) := by
    suffices b ∈ AddSubgroup.closure (orbit (op h a) A) by
      rwa [← Submodule.span_int_eq_addSubgroupClosure] at this
    refine AddSubgroup.closure_mono ?_ hw
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,n,rfl⟩ := ht u hu
    exact ⟨_,⟨v,hv,rfl⟩,n,rfl⟩
  have h' := span b hb hm
  have h'' : b ∈ AddSubgroup.closure (orbit (op h a) S) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure]; exact h'
  obtain ⟨y,hy,ey⟩ := inside h''
  have hq : q z - q y = 0 := by
    rw [← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨w,?_⟩
    change boundary3 w = z.val - y.val
    rw [show y.val = z.val - boundary3 w from ey,sub_sub_cancel]
  change q z ∈ P
  rw [sub_eq_zero.mp hq]
  exact hy

-- General character lemma from lead 01, RudolphReal.Proofs (private
-- helpers ev through bound). Apply it here to integral second homology.
section
open LaurentPolynomial
variable {D : Type} [AddGroup D]
private abbrev V (D : Type) [AddGroup D] := Module.Dual ℝ (D →+ ℝ)

private def ev : D →+ V D :=
  AddMonoidHom.mk' (fun d => { toFun := fun χ => χ d
                               map_add' := fun _ _ => rfl
                               map_smul' := fun _ _ => rfl } : D → V D)
    (fun a b => LinearMap.ext fun χ => map_add χ a b)

private def shift (R : ℤ → D →+ D) (n : ℤ) : Module.End ℝ (V D) :=
  (show Module.End ℝ (D →+ ℝ) from
    { toFun := fun χ => χ.comp (R n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).dualMap

private theorem fd (M : Type) [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M] :
    Module.Finite ℝ (Module.Dual ℝ M) := by infer_instance

private theorem enough (R : ℤ → D →+ D) (S : Set D) (fin : S.Finite)
    (gen : AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤)
    (p : ℕ) [Fact p.Prime] [Finite (D →+ ZMod p)]
    [Module (LaurentPolynomial ℝ) (V D)] [IsScalarTower ℝ (LaurentPolynomial ℝ) (V D)]
    (step : ∀ n x, T (R := ℝ) n • ev x = ev (R n x)) : Module.Finite ℝ (D →+ ℝ) := by
  let B := Submodule.span (LaurentPolynomial ℝ) (ev '' S)
  have inB (x : D) : ev x ∈ B := by
    have h : x ∈ AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} := by
      rw [gen]; trivial
    induction h using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨s,hs,n,rfl⟩ := hy
      rw [← step]
      exact B.smul_mem _ (Submodule.subset_span ⟨s,hs,rfl⟩)
    | zero => rw [map_zero]; exact B.zero_mem
    | add x y _ _ h k => rw [map_add]; exact B.add_mem h k
    | neg x _ h => rw [map_neg]; exact B.neg_mem h
  let a := ev.codRestrict B inB
  have : Module.Finite (LaurentPolynomial ℝ) ↥B :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (fin.image ev))
  have dim : Module.Finite ℝ ↥B := by
    refine RudolphLaurentDual.finite ↥B ?_
    intro f
    have hz := RudolphResidue.vanish p R S fin gen (f.toAddMonoidHom.comp a) (by
      intro n x
      have h : a (R n x) = T (R := ℝ) n • a x := Subtype.ext (step _ _).symm
      exact (congrArg f h).trans (map_smul f _ _))
    apply LinearMap.ext
    rintro ⟨v,hv⟩
    change f ⟨v,hv⟩ = 0
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s,_,rfl⟩ := hy
      exact DFunLike.congr_fun hz s
    | zero => exact map_zero f
    | add x y hx hy h k =>
      exact (map_add f ⟨x,hx⟩ ⟨y,hy⟩).trans ((congrArg₂ (· + ·) h k).trans (zero_add _))
    | smul r x hx h => exact (map_smul f r ⟨x,hx⟩).trans ((congrArg (r • ·) h).trans (smul_zero _))
  let F : (D →+ ℝ) →ₗ[ℝ] Module.Dual ℝ B :=
    LinearMap.mk₂ ℝ (fun χ v => v.val χ) (fun χ ψ v => map_add v.val χ ψ)
      (fun r χ v => map_smul v.val r χ) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have : Module.Finite ℝ (Module.Dual ℝ B) := fd ↥B
  apply Module.Finite.of_injective F
  intro χ ψ h
  exact AddMonoidHom.ext fun x => DFunLike.congr_fun h (a x)

private theorem bound (R : ℤ → D →+ D) (S : Set D) (fin : S.Finite)
    (gen : AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤)
    (hz : ∀ x, R 0 x = x) (hm : ∀ u v x, R u (R v x) = R (u+v) x)
    (p : ℕ) [Fact p.Prime] [Finite (D →+ ZMod p)] : Module.Finite ℝ (D →+ ℝ) := by
  let F : LaurentPolynomial ℝ →ₐ[ℝ] Module.End ℝ (V D) :=
    AddMonoidAlgebra.lift ℝ (Module.End ℝ (V D)) ℤ {
      toFun := fun n => shift R n.toAdd
      map_one' := by
        apply LinearMap.ext
        intro v
        apply LinearMap.ext
        intro χ
        change v (χ.comp (R 0)) = v χ
        exact congrArg v (AddMonoidHom.ext fun x => congrArg χ (hz x))
      map_mul' := by
        intro u v
        apply LinearMap.ext
        intro m
        apply LinearMap.ext
        intro χ
        change m (χ.comp (R (u.toAdd+v.toAdd))) = m ((χ.comp (R u.toAdd)).comp (R v.toAdd))
        exact congrArg m (AddMonoidHom.ext fun x => congrArg χ (hm _ _ x).symm) }
  let _ : Module (LaurentPolynomial ℝ) (V D) := Module.compHom (V D) F.toRingHom
  have : IsScalarTower ℝ (LaurentPolynomial ℝ) (V D) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change F (algebraMap ℝ _ r) v = r • v
    rw [AlgHom.commutes]
    rfl
  refine enough R S fin gen p ?_
  intro n x
  change F (T n) (ev x) = ev (R n x)
  unfold F; rw [T,AddMonoidAlgebra.lift_single,one_smul]
  rfl

end

theorem passage : Passage_Stmt := by
  intro X G _ _ _ x π W h l _ a ha small p _ m
  obtain ⟨R,z,add,_,s,fs,gen⟩ := integer h l a ha small
  let _ := residue W.TotalSpace p m
  exact real W.TotalSpace (bound R s fs gen z add p)

end
end Frontier.RudolphRealOrbit
