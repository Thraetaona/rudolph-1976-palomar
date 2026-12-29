module

public import Frontier.RudolphDual4Page.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Page
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry FreeAddCommGroup
open scoped unitInterval
noncomputable section

open Frontier.RudolphDual4Rank Frontier.RudolphNodeData
theorem lag : Lag_Stmt := by
  intro k X Y _ _ _ K A F p h le L V P _ ω nd iso hn
  obtain ⟨e,he⟩ := RudolphPageH1.iso k L
  have comp : restriction k le L 0 = e.toLinearMap.comp (pull k (sub p le)) := by
    rw [he 0]
    apply LinearMap.ext
    intro a
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  have dim : Module.finrank k P = Module.finrank k (LinearMap.range (pull k (sub p le))) := by
    have pp : P = (LinearMap.range (pull k (sub p le))).map e.toLinearMap := by
      change LinearMap.range (restriction k le L 0) = _
      rw [comp,LinearMap.range_comp]
    rw [pp]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
  have hv : Module.finrank k V ≤ 2 * Module.finrank k P := by
    rw [dim, ← e.finrank_eq]
    exact hn
  apply (Submodule.eq_of_le_of_finrank_le iso _).symm
  rw [LinearMap.BilinForm.finrank_orthogonal nd]
  exact Nat.sub_le_iff_le_add.mpr (by simpa only [two_mul] using hv)

/- The counting and surgery arguments below use the same identifications
as RudolphAlternative and RudolphNodeData. Rank is used only after
nondegeneracy is known. -/
theorem count : Count_Stmt := by
  intro n m kn idx pos G a p _ ζ rev sel B _ K A F Z h x le R k tot c hc keep H D fill inj V
  obtain ⟨ω,ev,_,_,iso⟩ := tot.2.2.2 c hc
  obtain ⟨T,act,isom⟩ := symplectic k _ _ c keep ω ev
  have stable (v) (hv : v ∈ LinearMap.range (restriction k le R.lines 0)) :
      T v ∈ LinearMap.range (restriction k le R.lines 0) := by
    change T.toLinearMap v ∈ _
    rw [act]
    exact tot.2.1 1 v hv
  refine ⟨ω,ev,?_⟩
  intro q conj diag f b nd spl
  have lag := lag le R.lines tot.1 ω nd (iso D fill).1 inj
  let r := restriction k le R.lines 0
  have close : Close G a p ζ rev := sel.2.2.2.2.2.2.2.2.2.2
  have turn (v : V) : time G.D (fun j => ζ ^ j) (q v) = q (T v) := by
    rw [← diag]
    exact congrArg q (LinearMap.congr_fun act.symm v)
  apply close b f (transport q r ω lag) (LinearMap.BilinForm.Nondegenerate.congr q nd)
  · intro w
    obtain ⟨v,rfl⟩ := q.surjective w
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [← conj z,through,through]
    obtain ⟨_,onZ,_,_,nat⟩ := RudolphScalars.frobenius_action p
    let j := (sub Z.proj le).comp (slice R.lines 0)
    have e := (nat j).2 ((RudolphCocycles.coboundary (GaloisField p 2) (Slice Z A h)).mkQ z)
    exact Iff.trans (iff_of_eq (congrArg (fun v => v ∈ LinearMap.range r)
      (onZ (Slice Z A h) z).symm)) e
  · rintro _ ⟨u,rfl⟩
    change time G.D _ (q (r u)) ∈ _
    rw [turn]
    exact (through q r _).mpr (stable _ ⟨u,rfl⟩)
  · intro x y
    obtain ⟨v,rfl⟩ := q.surjective x
    obtain ⟨w,rfl⟩ := q.surjective y
    rw [turn,turn]
    simpa [b] using isom v w
  · exact spl

private theorem real :
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X} (le : A ⊆ K)
    (R : Return F W h l u x), Total ℝ le R →
    ∀ (c : C₂ (Slice W A h)), boundary2 c = 0 →
    ∀ g, RudolphOriented.preserves (R.act g) c →
      let H₀ := fun y : ↥(W.proj ⁻¹' K) => h y.val
      ∀ D, Filling R.lines (sub W.proj le) H₀ c D → Enough ℝ (sub W.proj le) →
      let V := H1 ℝ (Slice W A h)
      ∃ b : LinearMap.BilinForm ℝ V, reads c b ∧ (b.Nondegenerate →
        ∀ {N : ℕ} (B : Forest N) {k E : Type} [Field k] [AddCommGroup E] [Module k E]
          (f : (Fin N → k) →ₗ[k] E) (i : Fin N) (p S : ℕ) [Fact p.Prime]
          {Y Z : Type} [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]
          [AddCommGroup Z] [Module (ZMod p) Z] [Finite Z]
          (s r : ℕ) (T : Y →ₗ[ZMod p] Y) (P : Points B f i p s r T Z),
        S ∣ s → (s : ZMod p) ≠ 0 →
        ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
          (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
          Compatible ω J U → Surgery b (action ℝ R g) ω U →
          ∀ (m : ℕ) (A : Fin m → Atlas),
          let L := fun i => (A i).curve
          Nonempty (Action L J U) →
          ∀ e : (Σ a, FixedPlace (L a)) ≃ Center P,
            (∀ v, ((L v.1).place v.2.val).angle = turn P (e v)) →
              RudolphFinish.Return B f i p S) := by
  intro X G _ _ _ K A F W l u h x le R tot c hc g pres H₀ D fill inj V
  obtain ⟨b,read,skew,_,iso⟩ := tot.2.2.2 c hc
  obtain ⟨turn,eq,act⟩ := symplectic ℝ _ _ c pres b read
  have refl : b.IsRefl := by
    intro a d ad
    exact (skew d a).trans ((congrArg Neg.neg ad).trans neg_zero)
  have stable (v) (hv : v ∈ LinearMap.range (restriction ℝ le R.lines 0)) :
      turn v ∈ LinearMap.range (restriction ℝ le R.lines 0) := by
    change turn.toLinearMap v ∈ _
    rw [eq]
    exact tot.2.1 g v hv
  refine ⟨b,read,?_⟩
  intro nd N B k E _ _ _ f i p S hp Y Z _ _ _ _ _ _ s r T P div nz H _ _ _ ω J U compat
    surgery m atl L a e angles
  have lag := lag le R.lines tot.1 b nd (iso D fill).1 inj
  have cop : p.Coprime s :=
    hp.out.coprime_iff_not_dvd.mpr (fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have positive : ω.Nondegenerate := by
    constructor
    · intro y hy
      by_contra ne
      exact (compat.positive y ne).ne' (hy _)
    intro y hy
    let v := J.symm y
    have jv : J v = y := J.apply_symm_apply _
    by_contra ne
    have hv : v ≠ 0 := fun h0 => ne (jv.symm.trans (by rw [h0,map_zero]))
    exact (compat.positive v hv).ne' (by rw [jv]; exact hy v)
  let r₀ := restriction ℝ le R.lines 0
  let q := (LinearMap.comp b r₀).flip
  let M := ↥(LinearMap.range q)
  let _ : Module.Finite ℝ V := tot.1
  obtain ⟨proj,hproj⟩ := surgery.proj.exists_extend
  have agree (y) (hy : y ∈ b.orthogonal surgery.seam) :
      proj y = surgery.proj ⟨y,hy⟩ := LinearMap.congr_fun hproj ⟨y,hy⟩
  have inv (y) : turn y ∈ surgery.seam ↔ y ∈ surgery.seam := by
    change turn.toLinearMap y ∈ surgery.seam ↔ _
    rw [eq]
    exact surgery.invariant y
  have motion (v) (hv : v ∈ b.orthogonal surgery.seam) : turn v ∈ b.orthogonal surgery.seam := by
    intro w hw
    obtain ⟨y,rfl⟩ := turn.surjective w
    change b (turn y) (turn v) = 0
    rw [act]
    exact hv y ((inv y).mp hw)
  have cut : Cutting (H1 ℝ ↥(W.proj ⁻¹' K)) V M ω U := by
    refine ⟨b,_,r₀,_,surgery.seam,turn,proj,seqOfLag b r₀ lag,nd,refl,surgery.iso,
      act,inv,stable,?_,?_,?_⟩
    · intro y
      obtain ⟨v,rfl⟩ := surgery.onto y
      exact ⟨v.val,v.property,agree v.val v.property⟩
    · intro v hv w hw
      rw [agree _ hv,agree _ hw]
      exact surgery.cap _ _
    · intro v hv
      rw [agree _ hv,agree _ (motion _ hv)]
      exact surgery.motion _ _ (LinearMap.congr_fun eq.symm v)
  exact ⟨Y,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    s,r,T,P,div,cop,H1 ℝ ↥(W.proj ⁻¹' K),V,M,H,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ω,J,U,
    positive,compat,⟨cut⟩,m,atl,a,e,angles⟩

theorem node : Node_Stmt := by
  intro N p hp X G _ _ _ K A F W l u h x Y C _ _ _ _ k V _ _ _ _ _ B f i le R T j s r S
    z c D div nz tot hc keep fill test rest
  let g := RudolphOnSheets.motion p r (B.copies i) u (j z).val
  obtain ⟨b,read,go⟩ := real le R tot c hc g (keep g) D fill test
  obtain ⟨nd,P,H,_,_,_,ω,J,U,comp,⟨surg⟩,m,atl,a,e,angles⟩ := rest b read
  let U₀ : Submodule (ZMod p) C := Submodule.span (ZMod p) {z}
  let _ : Finite (C ⧸ U₀) := Finite.of_surjective U₀.mkQ U₀.mkQ_surjective
  exact go nd B f i p S s r _ P div nz ω J U comp surg m atl a e angles

end
end Frontier.RudolphDual4Page
