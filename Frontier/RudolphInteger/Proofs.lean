module

public import Frontier.RudolphInteger.Statements
public import Frontier.RudolphTwo.Proofs
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphInteger
open Frontier.RudolphSingular Frontier.RudolphTwo Frontier.RudolphCyclicRank
  Frontier.RudolphCircle Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
  Frontier.RudolphFieldShift FreeAddCommGroup
noncomputable section

theorem descend {U V F : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup F]
    (q : U →+ V) (χ : U →+ F) (h : q.ker ≤ χ.ker) :
    ∃ g : q.range →+ F, ∀ u, g (q.rangeRestrict u) = χ u := by
  obtain ⟨i,hi⟩ := q.rangeRestrict_surjective.hasRightInverse
  let x : {f : U →+ F // q.rangeRestrict.ker ≤ f.ker} := ⟨χ,by rwa [AddMonoidHom.ker_rangeRestrict]⟩
  exact ⟨q.rangeRestrict.liftOfRightInverse i hi x,
    AddMonoidHom.liftOfRightInverse_comp_apply _ i hi x⟩

theorem extension {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    (P : AddSubgroup A) (g : P →+ ZMod p) :
    ∃ l : A →+ ZMod p, ∀ x : P, l x.val = g x := by
  let S : Submodule (ZMod p) A := AddSubgroup.toZModSubmodule p P
  let a : S →+ ZMod p := g
  let G := a.toZModLinearMap p
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (p := S) G
  exact ⟨f.toAddMonoidHom,fun x => DFunLike.congr_fun hf (⟨x.val,x.property⟩ : S)⟩

theorem extend : Extend_Stmt := by
  intro U V _ _ _ d p _ χ
  let N := (nsmulAddMonoidHom (α := U) p).range
  let q := QuotientAddGroup.mk' N
  let _ : Module (ZMod p) (U ⧸ N) :=
    QuotientAddGroup.zmodModule (fun u => ⟨u,rfl⟩)
  let r := q.comp d.ker.subtype
  have h : r.ker ≤ χ.ker := by
    intro x hx
    obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff x.val).mp (show q x.val = 0 from hx)
    change p • u = x.val at hu
    have hdu : d u = 0 := by
      have h0 : (p:ℤ) • d u = 0 := by
        rw [natCast_zsmul,← map_nsmul,hu]
        exact x.property
      exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have he : x = p • (⟨u,hdu⟩ : d.ker) := Subtype.ext hu.symm
    rw [he,AddMonoidHom.mem_ker,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨g,hg⟩ := descend r χ h
  obtain ⟨f,hf⟩ := extension _ g
  exact ⟨f.comp q,fun x => (hf (r.rangeRestrict x)).trans (hg x)⟩

variable {X k : Type} [TopologicalSpace X] [Field k]

theorem kills_exact (f g : C₂ X →+ k) (b : Edge X → k)
    (e : (fun t => f (of t)) - (fun t => g (of t)) = δ b)
    (x : Z X) : f x.val = g x.val := by
  have dec : f - g = (lift b).comp boundary2 := by
    apply lift_ext
    intro t
    simp only [AddMonoidHom.comp_apply,boundary2,lift_apply_of,map_sub,map_add]
    exact congr_fun e t
  apply sub_eq_zero.mp
  change (f - g) x.val = 0
  rw [dec,AddMonoidHom.comp_apply,show boundary2 x.val = 0 from x.property,map_zero]

theorem residue : Residue_Stmt := by
  intro X _ p _ fin
  choose f hf using fun (χ : D X →+ ZMod p) => extend boundary2 p (χ.comp (cl X))
  let z (χ : D X →+ ZMod p) (t : Tri X) := f χ (of t)
  have hz (χ : D X →+ ZMod p) : Closed (z χ) := by
    intro t
    let w := boundary3 (of t)
    let c : Z X := ⟨w,zero₂ _⟩
    have e : cl X c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨of t,rfl⟩
    have h : f χ (boundary3 (of t)) = χ (cl X c) := hf χ c
    rw [e,map_zero,boundary3,lift_apply_of,map_sub,map_add,map_sub] at h
    exact h
  let _ : Finite (Module.Dual (ZMod p) (H2 (ZMod p) X)) := Module.finite_of_finite (ZMod p)
  apply Finite.of_injective (fun χ => toDual (z χ) (hz χ))
  intro χ ψ h
  obtain ⟨b,hb⟩ := (same (hz χ) (hz ψ)).mp h
  apply AddMonoidHom.ext
  intro a
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (B X) a
  exact (hf χ c).symm.trans ((kills_exact (f χ) (f ψ) b hb c).trans (hf ψ c))

def scalar (k : Type) [Field k] {S : Type} [TopologicalSpace S] :
    FreeAddCommGroup C(S,X) →+ Chains k (Basis X S) := lift (gen k ∅)

theorem comm₂ (k : Type) [Field k] (c : C₂ X) :
    rel2 k ∅ (scalar k c) = scalar k (boundary2 c) := by
  suffices (rel2 k (∅ : Set X)).toAddMonoidHom.comp (scalar k) =
      (scalar k).comp boundary2 from DFunLike.congr_fun this c
  apply lift_ext
  intro t
  simp only [scalar,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,lift_apply_of,
    face₂,boundary2,map_sub,map_add]

theorem comm₃ (k : Type) [Field k] (w : C₃ X) :
    rel3 k ∅ (scalar k w) = scalar k (boundary3 w) := by
  suffices (rel3 k (∅ : Set X)).toAddMonoidHom.comp (scalar k) =
      (scalar k).comp boundary3 from DFunLike.congr_fun this w
  apply lift_ext
  intro t
  simp only [scalar,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,lift_apply_of,
    face₃,boundary3,map_sub,map_add]

def cycle (k : Type) [Field k] :
    Z X →+ LinearMap.ker (rel2 k (∅ : Set X)) :=
  ((scalar k).comp (Z X).subtype).codRestrict _ fun c => by
    change rel2 k ∅ (scalar k c.val) = 0
    rw [comm₂,show boundary2 c.val = 0 from c.property,map_zero]


def passage {U V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (b : V →ₗ[k] U) (p : W →ₗ[k] V)
    (a : Z X →+ LinearMap.ker b) (h : ∀ c ∈ B X, (a c).val ∈ LinearMap.range p) :
    D X →+ (LinearMap.ker b ⧸ (LinearMap.range p).comap (LinearMap.ker b).subtype) :=
  let K := (LinearMap.range p).comap (LinearMap.ker b).subtype
  QuotientAddGroup.lift (B X) (K.mkQ.toAddMonoidHom.comp a) (by
    intro c hc
    change K.mkQ (a c) = 0
    exact (Submodule.Quotient.mk_eq_zero K).mpr (h c hc))

def toField (k : Type) [Field k] (X : Type) [TopologicalSpace X] : D X →+ H2 k X :=
  passage (rel2 k (∅ : Set X)) (rel3 k ∅) (cycle k) (by
    rintro c ⟨w,hw⟩
    exact ⟨scalar k w,(comm₃ k w).trans (congrArg (scalar k) hw)⟩)

def read (X : Type) [TopologicalSpace X] : Module.Dual ℝ (H2 ℝ X) →ₗ[ℝ] (D X →+ ℝ) :=
  { toFun := fun f => f.toAddMonoidHom.comp (toField ℝ X)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem restrict_zero {U V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (b : V →ₗ[k] U) (p : W →ₗ[k] V)
    {f : V →ₗ[k] k} {hf : f.comp p = 0} (h : f = 0) : restrictDual b p f hf = 0 := by
  apply LinearMap.ext
  intro c
  obtain ⟨v,rfl⟩ := ((LinearMap.range p).comap (LinearMap.ker b).subtype).mkQ_surjective c
  change f v.val = 0
  rw [h]; rfl

theorem real : Real_Stmt := by
  intro X _ fin
  refine @dual_finite ℝ (H2 ℝ X) _ _ _ ?_
  apply Module.Finite.of_injective (read X)
  apply (injective_iff_map_eq_zero (read X)).mpr
  intro a ha
  obtain ⟨z,hz,rfl⟩ := onto a
  let f := (realize z).toAddMonoidHom.comp (scalar ℝ)
  have h : (boundary2 (X := X)).ker ≤ f.ker := by
    intro x hx
    exact DFunLike.congr_fun ha (cl X ⟨x,hx⟩)
  obtain ⟨g,hg⟩ := descend _ f h
  obtain ⟨u,hu⟩ := (Module.Baer.of_isDivisibleBy (A := ℝ)).extension_property_addMonoidHom
    _ (boundary2 (X := X)).range.subtype_injective g
  have eq (t : Tri X) : z t = δ (fun e => u (of e)) t := by
    have e : u (boundary2 (of t)) = f (of t) :=
      (DFunLike.congr_fun hu (boundary2.rangeRestrict (of t))).trans (hg _)
    change u (boundary2 (of t)) = realize z (scalar ℝ (of t)) at e
    rw [scalar,lift_apply_of,on_gen,boundary2,lift_apply_of,map_sub,map_add] at e
    exact e.symm
  have zero : Closed (0 : Tri X → ℝ) := by intro t; simp
  rw [(same hz zero).mpr ⟨_,(sub_zero _).trans (funext eq)⟩]
  have he : realize (0 : Tri X → ℝ) = 0 := ext_gen _ _ (on_gen _)
  unfold toDual
  exact restrict_zero _ _ he

end
end Frontier.RudolphInteger
