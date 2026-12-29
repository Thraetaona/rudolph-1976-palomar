module

public import Frontier.RudolphActualPair.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphActualPair
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochain
  Frontier.RudolphCochainEnds Frontier.RudolphCochainCover Frontier.RudolphPairRank
open scoped unitInterval
noncomputable section

variable {k X J : Type} [Field k] [TopologicalSpace X] [TopologicalSpace J] {A : Set X}

/-- Linearize triangle defects on the basis of non-boundary triangles. -/
def diff (k : Type) [Field k] (A : Set X) : allowed k A →ₗ[k] co k A Δ2 :=
  let f : allowed k A →ₗ[k] (RudolphCochainCover.Rel A Δ2 → k) :=
    { toFun := fun z a => z.val (e01 a.val) + z.val (e12 a.val) - z.val (e02 a.val)
      map_add' := by
        intro x y
        funext a
        simp only [Submodule.coe_add,Pi.add_apply]
        abel
      map_smul' := by
        intro r z
        funext a
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_sub,smul_add,RingHom.id_apply] }
  (Finsupp.llift k k k _).toLinearMap.comp f

def edge (k : Type) [Field k] (A : Set X) : allowed k A →ₗ[k] closed k ↥A where
  toFun z := ⟨pre k A z.val,z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma onto : Function.Surjective (edge k A) := by
  intro b
  let i (u : Edge ↥A) := (RudolphSmall.incl A).comp u
  have hi : Function.Injective i := fun u v h =>
    ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
  let z := Function.extend i b.val (fun _ => 0)
  have eq : pre k A z = b.val := funext fun u => hi.extend_apply b.val (fun _ => 0) u
  exact ⟨⟨z,show pre k A z ∈ closed k ↥A from eq.symm ▸ b.property⟩,Subtype.ext eq⟩

lemma at_triangle (z : allowed k A) (a : Tri X) :
    diff k A z (gen k A a) = z.val (e01 a) + z.val (e12 a) - z.val (e02 a) := by
  by_cases h : ∀ t, a t ∈ A
  · let b : Tri ↥A := ⟨fun t => ⟨a t,h t⟩,by fun_prop⟩
    rw [gen,dite_eq_left h,map_zero,eq_comm,sub_eq_zero]
    exact (edge k A z).property b
  · rw [gen,dite_eq_right h]
    simp [diff]

lemma complex (z : allowed k A) : D k A (diff k A z) = 0 := by
  funext u
  change diff k A z (rel3 k A (gen k A u)) = 0
  rw [tetra,map_sub,map_add,map_sub,at_triangle,at_triangle,at_triangle,at_triangle]
  have h1 : e01 (f0 u) = e12 (f3 u) := rfl
  have h2 : e12 (f0 u) = e12 (f1 u) := rfl
  have h3 : e02 (f0 u) = e12 (f2 u) := rfl
  have h4 : e01 (f1 u) = e02 (f3 u) := rfl
  have h5 : e02 (f1 u) = e02 (f2 u) := rfl
  have h6 : e01 (f2 u) = e01 (f3 u) := rfl
  rw [h1,h2,h3,h4,h5,h6]
  abel

lemma differential (z : allowed k A) : diff k A z = 0 ↔ z.val ∈ closed k X := by
  constructor
  · intro h a
    have e := at_triangle z a
    rw [h,LinearMap.zero_apply,eq_comm,sub_eq_zero] at e
    exact e
  · intro h
    apply onGenerators
    intro a
    rw [at_triangle,h a,sub_self,LinearMap.zero_apply]

lemma exact_boundary (a : co k A Δ2) :
    a ∈ (cob1 k A).range ↔ ∃ z, edge k A z = 0 ∧ diff k A z = a := by
  constructor
  · rintro ⟨g,rfl⟩
    let t := fun e : Edge X => g (gen k A e)
    have zero : pre k A t = 0 := by
      funext u
      have all : ∀ i, ((RudolphSmall.incl A).comp u) i ∈ A := fun i => (u i).property
      change g (gen k A ((RudolphSmall.incl A).comp u)) = 0
      rw [gen,dite_eq_left all,map_zero]
    let z : allowed k A := ⟨t,show pre k A t ∈ closed k ↥A by rw [zero]; exact (closed _ _).zero_mem⟩
    refine ⟨z,Subtype.ext zero,?_⟩
    apply onGenerators
    intro u
    change diff k A z (gen k A u) = g (rel2 k A (gen k A u))
    rw [at_triangle,normal,map_sub,map_add]
  · rintro ⟨z,hz,rfl⟩
    let g : co k A I := Finsupp.llift k k k _ fun e => z.val e.val
    have edgeval (e : Edge X) : g (gen k A e) = z.val e := by
      by_cases he : ∀ t, e t ∈ A
      · let u : Edge ↥A := ⟨fun t => ⟨e t,he t⟩,by fun_prop⟩
        rw [gen,dite_eq_left he,map_zero]
        exact (congrFun (congrArg Subtype.val hz) u).symm
      · rw [gen,dite_eq_right he]
        simp [g]
    refine ⟨g,?_⟩
    apply onGenerators
    intro u
    change g (rel2 k A (gen k A u)) = diff k A z (gen k A u)
    rw [normal,map_sub,map_add,edgeval,edgeval,edgeval,at_triangle]


lemma structure_map (k : Type) [Field k] (A : Set X) : ∃ P : Model k A, Realizes k A P := by
  obtain ⟨u,hu⟩ := (coboundary k X).mkQ.exists_extend
  let M := boundaries k A
  obtain ⟨L,hL⟩ := M.mkQ.exists_extend
  have read (a : LinearMap.ker (D k A)) : L a.val = M.mkQ a := LinearMap.ext_iff.mp hL a
  let U := u.domRestrict (allowed k A)
  have abs (a : allowed k A) (ha : a.val ∈ closed k X) :
      U a = (coboundary k X).mkQ ⟨a.val,ha⟩ := LinearMap.ext_iff.mp hu ⟨a.val,ha⟩
  have h₁ (x : H1 k X) : ∃ z, U z = x ∧ diff k A z = 0 := by
    obtain ⟨z,rfl⟩ := (coboundary k X).mkQ_surjective x
    let w : allowed k A := ⟨z.val,(RudolphCocycles.pull (RudolphSmall.incl A) z).property⟩
    exact ⟨w,abs w z.property,(differential w).mpr z.property⟩
  have h₂ (y : H2 k A) : ∃ z, L z = y ∧ D k A z = 0 := by
    have sur := @Submodule.mkQ_surjective k (LinearMap.ker (D k A)) _ _ _ M
    obtain ⟨z,hz⟩ := sur y
    exact ⟨z.val,(read z).trans hz,z.property⟩
  have natural (z : allowed k A) (hz : diff k A z = 0) :
      (coboundary k ↥A).mkQ (edge k A z) = res k A (U z) := by
    rw [abs z ((differential z).mp hz)]
    rfl
  have extends_zero (b : closed k ↥A) (hb : (coboundary k ↥A).mkQ b = 0) :
      ∃ z, edge k A z = b ∧ diff k A z = 0 ∧ U z = 0 := by
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hb
    let t := Function.extend (Subtype.val : ↥A → X) v (fun _ => 0)
    have tv (a : ↥A) : t a.val = v a := Subtype.val_injective.extend_apply v _ a
    let z := fun e : Edge X => t (e 1) - t (e 0)
    have closedZ : z ∈ closed k X := by
      intro a
      simp only [z,e01,e12,e02,ContinuousMap.coe_mk]
      abel
    have ext : pre k A z = b.val := by
      funext e
      rw [hv]
      exact congrArg₂ (· - ·) (tv _) (tv _)
    let w : allowed k A := ⟨z,show pre k A z ∈ closed k ↥A by rw [ext]; exact b.property⟩
    refine ⟨w,Subtype.ext ext,(differential w).mpr closedZ,?_⟩
    rw [abs w closedZ,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨t,fun _ => rfl⟩
  have rel (a : co k A Δ2) (ha : D k A a = 0) :
      L a = 0 ↔ ∃ z, edge k A z = 0 ∧ diff k A z = a := by
    let z : LinearMap.ker (D k A) := ⟨a,ha⟩
    have iff := Submodule.Quotient.mk_eq_zero (x := z) M
    rw [← exact_boundary]
    change L z.val = 0 ↔ z ∈ M
    rw [read]
    exact iff
  have bd := (coboundary k ↥A).mkQ_surjective
  let P : Model k A :=
    ⟨edge k A,U,(coboundary k ↥A).mkQ,diff k A,D k A,L,onto,h₁,
      bd,h₂,natural,complex,extends_zero,rel⟩
  exact ⟨P,rfl,fun _ => rfl,at_triangle,rfl,read,abs⟩

theorem pair : Pair_Stmt := by
  intro k _ X _ A
  obtain ⟨P,hP⟩ := structure_map k A
  obtain ⟨b,hb⟩ := P.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr P.bdRep)
  let q := P.read.domRestrict (LinearMap.ker P.D)
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨z,he,hz⟩ := P.relRep y
    exact ⟨⟨z,hz⟩,he⟩
  obtain ⟨v,hv⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let H := (LinearMap.ker P.D).subtype.comp v
  obtain ⟨δ,_,_,eq,ker,_⟩ := representatives (res k A) P b H (LinearMap.ext_iff.mp hb)
    (fun y => ⟨LinearMap.ext_iff.mp hv y,(v y).property⟩)
  exact ⟨P,δ,hP,eq,ker⟩

end
end Frontier.RudolphActualPair
