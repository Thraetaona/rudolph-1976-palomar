module

public import Frontier.RudolphCyclicRank.Statements
public import Frontier.RudolphOrbitSpan.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphCyclicRank
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover Frontier.RudolphFieldShift Frontier.RudolphOrbitSpan
open LaurentPolynomial
noncomputable section

variable {V k : Type} [Field k] [AddCommGroup V] [Module k V]

theorem span_finite (E : V ≃ₗ[k] V) (Z B : Submodule k V)
    (stable : ∀ x, E x ∈ Z ↔ x ∈ Z)
    [Module (LaurentPolynomial k) (Z ⧸ B.comap Z.subtype)]
    [IsScalarTower k (LaurentPolynomial k) (Z ⧸ B.comap Z.subtype)]
    (step : ∀ c : Z, ∃ v : Z, v.val = E c.val ∧
      T (R := k) 1 • (B.comap Z.subtype).mkQ c = (B.comap Z.subtype).mkQ v)
    (s : Set V) (fin : s.Finite)
    (rep : ∀ x ∈ Z, ∃ y ∈ Z, x-y ∈ B ∧
      y ∈ Submodule.span k (orbit (fun n => (E ^ n).toLinearMap) s)) :
    Module.Finite (LaurentPolynomial k) (Z ⧸ B.comap Z.subtype) := by
  let D := fun n : ℤ => (E ^ n).toLinearMap
  let K := B.comap Z.subtype
  have st (n : ℤ) (v : V) (h : v ∈ Z) : D n v ∈ Z := by
    change (E ^ n) v ∈ Z
    induction n using Int.induction_on with
    | zero => simpa
    | succ i ih => rw [add_comm,zpow_add,zpow_one,LinearEquiv.mul_apply,stable]; exact ih
    | pred i ih =>
      rw [← stable,← LinearEquiv.mul_apply,show E * E ^ (-↑i-1 : ℤ) = E ^ (1 + (-↑i-1) : ℤ) by rw [zpow_add,zpow_one],
        show (1:ℤ) + (-↑i-1) = -↑i by omega]
      exact ih
  obtain ⟨t,ft,sub,sp⟩ := seeds D (fun v => by simp [D])
    (fun n m v => by simp [D,zpow_add]) Z st s fin
  let a : t → Z := fun i => ⟨i.val,sub i.property⟩
  let _ : Finite t := ft
  let Q := Submodule.span (LaurentPolynomial k) (Set.range fun i => K.mkQ (a i))
  let P := (Q.restrictScalars k).comap K.mkQ
  have move (v : Z) (n : ℤ) : T (R := k) n • K.mkQ v =
      K.mkQ ⟨D n v.val,st n _ v.property⟩ := by
    have next (i : ℤ) : T (R := k) 1 • K.mkQ ⟨D i v.val,st i _ v.property⟩ =
        K.mkQ ⟨D (i+1) v.val,st _ _ v.property⟩ := by
      obtain ⟨w,hw,e⟩ := step ⟨D i v.val,st i _ v.property⟩
      refine e.trans (congrArg K.mkQ (Subtype.ext ?_))
      rw [hw]
      simp [D,add_comm i,zpow_add]
    induction n using Int.induction_on with
    | zero => simp [D]
    | succ i ih =>
      rw [add_comm,T_add,mul_smul,ih,next,add_comm]
    | pred i ih =>
      have h := next (-↑i-1)
      rw [sub_add_cancel,← ih] at h
      rw [sub_eq_neg_add,T_add,mul_smul,← h,← mul_smul,← T_add,neg_add_cancel,T_zero,one_smul,← sub_eq_neg_add]
  have gen : Submodule.span k (orbit D t) ≤ P.map Z.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,n,rfl⟩
    let i : t := ⟨x,hx⟩
    refine ⟨⟨_,st n x (sub hx)⟩,?_,rfl⟩
    change K.mkQ ⟨D n (a i).val,st n _ (a i).property⟩ ∈ Q
    rw [← move]
    exact Q.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have top : Q = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨v,rfl⟩ := K.mkQ_surjective w
    obtain ⟨y,hy,mem,span⟩ := rep v.val v.property
    obtain ⟨z,hz,e⟩ := gen (sp y hy span)
    have e' : K.mkQ v = K.mkQ z := by
      apply (Submodule.Quotient.eq K).mpr
      change v.val - z.val ∈ B
      rw [show z.val = y from e]
      exact mem
    rw [e']; exact hz
  exact ⟨top ▸ (show Q.FG from Submodule.fg_span (Set.finite_range _))⟩

variable {X : Type} [TopologicalSpace X] {x : X} {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore X X ℤ}

open Frontier.RudolphShiftHomology in
theorem translate_gen (h : Regular deg Z) (n : ℤ) (v : Tri Z.TotalSpace) :
    (act k h ^ n) (gen k ∅ v) =
      gen k ∅ ((RudolphShiftHomology.translate h n).comp v) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact congrArg (gen k ∅) (ContinuousMap.ext fun y => (atZero h (v y)).symm)
  | succ i ih =>
    rw [add_comm,zpow_add,zpow_one,LinearEquiv.mul_apply,ih,act_gen,add_comm]
    exact congrArg (gen k ∅) (ContinuousMap.ext fun y => (before h i (v y)).symm)
  | pred i ih =>
    apply (act k h).injective
    rw [act_gen,← LinearEquiv.mul_apply,
      show act k h * act k h ^ (-↑i-1 : ℤ) = act k h ^ (1 + (-↑i-1) : ℤ) by rw [zpow_add,zpow_one],
      show (1:ℤ) + (-↑i-1) = -↑i by omega,ih]
    apply congrArg (gen k ∅)
    apply ContinuousMap.ext
    intro y
    have e := before h (-↑i-1) (v y)
    rw [sub_add_cancel] at e
    exact e

theorem cyclic : Cyclic_Stmt := by
  intro X _ _ x t hi deg one Z h k _ small
  obtain ⟨s,fs,rep⟩ := small
  let _ : Finite (AddMonoidHom.id ℤ).ker := by rw [AddMonoidHom.ker_id]; infer_instance
  obtain ⟨u,fu,hu⟩ := lifts h (AddMonoidHom.id ℤ) 1 rfl s fs
  obtain ⟨M,tw,step,_,fin⟩ := RudolphDeckModule.deckModule t hi deg one Z h k
  let _ := M
  have fg : Module.Finite (LaurentPolynomial k) (H2 k Z.TotalSpace) := by
    refine span_finite (act k h) (LinearMap.ker (rel2 k ∅)) (LinearMap.range (rel3 k ∅))
      ?_ step _ (fu.image (gen k ∅)) ?_
    · intro v
      change rel2 k ∅ (act k h v) = 0 ↔ rel2 k ∅ v = 0
      rw [act,(chain k _ ∅ (up h) (fun _ => Iff.rfl)).2.1,EmbeddingLike.map_eq_zero_iff]
    · intro v hv
      obtain ⟨y,hy⟩ := rep v hv
      refine ⟨v - rel3 k ∅ y,?_,⟨y,by rw [sub_sub_cancel]⟩,?_⟩
      · rw [LinearMap.mem_ker,map_sub,(chain k _ ∅ (up h) (fun _ => Iff.rfl)).1,sub_zero]
        exact hv
      · refine Submodule.span_mono ?_ hy
        rintro _ ⟨b,hb,rfl⟩
        obtain ⟨c,hc,n,rfl⟩ := hu b hb
        refine ⟨_,⟨c,hc,rfl⟩,n,?_⟩
        rw [LinearEquiv.coe_coe,translate_gen]
        exact congrArg (fun m => gen k ∅ ((RudolphShiftHomology.translate h m).comp c))
          (show n • (1:ℤ) = n by simp)
  exact ⟨(fin fg).1,M,tw,fg,step,(fin fg).2⟩

end
end Frontier.RudolphCyclicRank
