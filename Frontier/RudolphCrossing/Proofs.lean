module

public import Frontier.RudolphCrossing.Statements
public import Frontier.RudolphZZZStep.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphCrossing
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochainCover
  Frontier.RudolphCochainEnds Frontier.RudolphStep Frontier.RudolphCoverRank
  Frontier.RudolphActualPair Frontier.RudolphStokes
open scoped unitInterval
noncomputable section

variable {X k : Type} [TopologicalSpace X] [Field k] {A : Set X}

open FreeAddCommGroup

theorem closedDiff (g : allowed k A) : cob k A (diff k A g) = 0 := by
  apply RudolphPairRank.onGenerators
  intro u
  exact congrFun (RudolphActualPair.complex g) u

theorem extend : Extend_Stmt := by
  intro k _ X _ A H det g
  rw [compactExact,det.2 _ (closedDiff g)]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv,dv⟩ := (exact_boundary (diff k A g)).mp ⟨u,hu.symm⟩
    have cl : diff k A (g-v) = 0 := by rw [map_sub,dv,sub_self]
    refine ⟨⟨_,(differential _).mp cl⟩,?_⟩
    change edge k A (g-v) = _
    rw [map_sub,hv,sub_zero]
  · rintro ⟨z,hz⟩
    let w : allowed k A := ⟨z.val,(pull (RudolphSmall.incl A) z).property⟩
    have d : diff k A w = 0 := (differential _).mpr z.property
    have e : edge k A w = edge k A g := hz
    have u : diff k A g ∈ (cob1 k A).range :=
      (exact_boundary _).mpr ⟨g-w,by rw [map_sub,e,sub_self],by rw [map_sub,d,sub_zero]⟩
    obtain ⟨u,hu⟩ := u
    exact ⟨u,hu.symm⟩

theorem raw (g : allowed k A) (H : X → ℝ) (d : Tet X) :
    second H (diff k A g) (gen k A d) = secondRaw H g.val d := by
  have val : second H (diff k A g) (gen k A d) =
      (step k H (e01 (f3 d) 1) - step k H (e01 (f3 d) 0)) *
        diff k A g (gen k A (f0 d)) := by
    by_cases all : ∀ x, d x ∈ A
    · have sub : ∀ x, f0 d x ∈ A := fun x => all _
      rw [gen,dite_eq_left all,map_zero,gen,dite_eq_left sub,map_zero (diff k A g),mul_zero]
    · rw [gen,dite_eq_right all]
      simp [second,e01,f3]
  rw [val,at_triangle]
  rfl

theorem bound (D : C₄ X) (b : co k A Δ3)
    (h : ∀ z : closed k X, vol z (fun d => b (gen k A d)) D = 0) : bounds (cap b D) := by
  classical
  by_contra hn
  unfold bounds at hn
  obtain ⟨f,nz,le⟩ := Submodule.exists_le_ker_of_notMem hn
  let z : closed k X :=
    ⟨fun e => f (Finsupp.single e 1),fun a => by
      have hf : f (face k a) = 0 := le (Submodule.subset_span ⟨a,rfl⟩)
      rw [face,map_sub,map_add,sub_eq_zero] at hf
      exact hf⟩
  apply nz
  rw [← h z]
  suffices eq : f.toAddMonoidHom.comp (cap b) = vol z (fun d => b (gen k A d)) by
    exact DFunLike.congr_fun eq D
  apply FreeAddCommGroup.lift_ext
  intro d
  · simp only [AddMonoidHom.comp_apply,cap,RudolphStokes.vol,lift_apply_of]
    have he (a : Edge X) (r : k) : f (Finsupp.single a r) = z.val a * r := by
      conv => lhs; rw [← mul_one r,← smul_eq_mul,← Finsupp.smul_single,map_smul,smul_eq_mul,mul_comm]
    exact he _ _

theorem cross : Cross_Stmt := by
  intro k _ X _ A H hc det D inj g zero
  apply (extend k A H det g).mp
  obtain ⟨near,c⟩ := (RudolphStep.product k X A H hc).2 (diff k A g)
  refine inj _ near ⟨_,c (closedDiff g)⟩ (bound _ _ ?_)
  intro z
  simpa only [raw] using zero z

end
end Frontier.RudolphCrossing
