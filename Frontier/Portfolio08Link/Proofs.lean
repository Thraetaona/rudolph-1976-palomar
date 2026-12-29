module

public import Frontier.Portfolio08Link.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
namespace Frontier.Portfolio08Link
open Canon Finsupp Frontier.Review07LensCobordism Frontier.Portfolio07Link
open Frontier.Portfolio02Characters

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {n m : ℕ}

abbrev co (X : Type) [TopologicalSpace X] (j : ℕ) := SingularSimplex X j → ℤ

/-- On a triangle ijk use f(ij)g(jk) - f(ik)δg(ijk). -/
def correction (f g : co X 1) (τ : SingularSimplex X 2) : ℤ :=
  f (τ.edge 0 1) * g (τ.edge 1 2) - f (τ.edge 0 2) * (D X).coboundary 1 g τ

def cross (η ξ : co X 2) (σ : SingularSimplex X 3) : ℤ :=
  η (σ.face 2) * ξ (σ.face 0) - η (σ.face 1) * ξ (σ.face 3)

lemma simplex (f g : co X 1) (σ : SingularSimplex X 3) :
    (D X).coboundary 1 f (σ.face 3) * g (σ.edge 2 3) -
      (D X).coboundary 1 g (σ.face 3) * f (σ.edge 2 3) =
    (D X).coboundary 2 (correction f g) σ +
      cross ((D X).coboundary 1 f) ((D X).coboundary 1 g) σ := by
  rw [EdgeTwist.coboundary_apply (k := 2), Fin.sum_univ_four]
  simp only [cross, correction, D, trivial_height, Units.val_one,
    EdgeTwist.trivial_coboundary_one, SingularSimplex.face_zero_eq_edge,
    SingularSimplex.face_one_eq_edge, SingularSimplex.face_two_eq_edge, SingularSimplex.edge_face]
  norm_num [Fin.succAbove]
  ring

lemma singleCap (η : co X 2) (g : co X 1) (σ : SingularSimplex X 3) :
    linearCombination ℤ g (capOne η (single σ 1)) = η (σ.face 3) * g (σ.edge 2 3) := by
  have hf : frontIndex (show 2 ≤ 3 by decide) = (3 : Fin 4).succAbove := by
    funext i; fin_cases i <;> rfl
  have hb : backIndex (show 2 + 1 = 3 from rfl) = ![2,3] := by funext i; fin_cases i <;> rfl
  have hh : σ.face 3 = σ.comp (affineSimplex (simplexVertex ∘ (3 : Fin 4).succAbove)) :=
    ContinuousMap.ext fun t => congrArg σ (map_eq_affineSimplex _ t)
  rw [capOne, EdgeTwist.cap_single, EdgeTwist.realize_single, one_zsmul,
    map_smul, map_smul, linearCombination_single, one_smul]
  simp only [hf,hb,D,trivial_height,Units.val_one,smul_eq_mul,one_mul,hh]
  exact congrArg (fun t => η (σ.comp (affineSimplex (simplexVertex ∘ (3 : Fin 4).succAbove))) * g t)
    (ContinuousMap.ext fun t => congrArg σ (map_eq_affineSimplex _ t).symm)

lemma integral (ν : TwistedChains X ℤ 3) (f g : co X 1) (η ξ : co X 2)
    (hf : (D X).coboundary 1 f = (n : ℤ) • η)
    (hg : (D X).coboundary 1 g = (m : ℤ) • ξ) :
    (n : ℤ) * linearCombination ℤ g (capOne η ν) -
      (m : ℤ) * linearCombination ℤ f (capOne ξ ν) =
    linearCombination ℤ (correction f g) ((D X).boundary 2 ν) +
      ((n : ℤ) * m) * linearCombination ℤ (cross η ξ) ν := by
  rw [EdgeTwist.linearCombination_boundary]
  induction ν using Finsupp.induction_linear with
  | zero => simp [capOne]
  | add a b ha hb =>
    simp only [capOne, map_add] at ha hb ⊢
    linear_combination ha + hb
  | single σ a =>
    have he := simplex f g σ
    rw [hf,hg] at he
    simp only [cross,Pi.smul_apply,smul_eq_mul] at he
    rw [← smul_single_one σ a]
    have hm (θ : co X 2) : capOne θ (a • single σ 1) = a • capOne θ (single σ 1) :=
      map_smul _ _ _
    rw [hm,hm,map_smul,map_smul,map_smul,map_smul,singleCap,singleCap,
      linearCombination_single,linearCombination_single,one_smul,one_smul]
    simp only [smul_eq_mul,cross]
    linear_combination a * he

theorem exchange : Exchange_Stmt := by
  intro X _ ν hd n m hn hm f g η ξ hf hg
  have hi := integral ν f g η ξ hf hg
  rw [hd,map_zero,zero_add] at hi
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
    ⟨linearCombination ℤ (cross η ξ) ν, ?_⟩)
  have hs : (n : ℚ) * (linearCombination ℤ g (capOne η ν) : ℤ) -
      (m : ℚ) * (linearCombination ℤ f (capOne ξ ν) : ℤ) =
      (n : ℚ) * m * (linearCombination ℤ (cross η ξ) ν : ℤ) := by exact_mod_cast hi
  rw [zsmul_eq_mul,mul_one]
  field_simp
  linarith

lemma capCycle {ν : TwistedChains X ℤ 3} (hd : (D X).boundary 2 ν = 0)
    {η : co X 2} (hη : (D X).coboundary 2 η = 0) : capOne η ν ∈ Cycles X := by
  rw [LinearMap.mem_ker,capOne, EdgeTwist.boundary_cap, D, EdgeTwist.trivial_inv,
    hd,hη,map_zero,map_zero,LinearMap.zero_apply,sub_zero,smul_zero]

lemma primitive [CompactSpace X] [T2Space X] {ν : TwistedChains X ℤ 3}
    (hν : Fundamental ν) {η : co X 2} (hη : (D X).coboundary 2 η = 0)
    (c : Cycles X) (hc : c.val = capOne η ν) (hx : n • cls c = 0) :
    ∃ f, (D X).coboundary 1 f = (n : ℤ) • η := by
  obtain ⟨hX,hB,hd,hgen⟩ := hν
  have hm : (D X).boundary 2 ν ∈ twistedWithin ℤ (manifoldBoundary 3 X) 2 := by
    rw [hd]; exact zero_mem _
  have ha := (D (↥(Set.univ : Set X))).capTheory_isAcyclicOn_univ_of_isLocalGenerator hX
    isOpen_univ hm (fun y _ => by rw [hB]; exact hgen y)
  have hp : (D X).cap (show 2 + 1 = 3 from rfl) ((n:ℤ) • η) ν ∈
      LinearMap.range ((D X).boundary 1) := by
    rw [map_smul,LinearMap.smul_apply, ← show c.val = (D X).cap _ η ν from hc]
    exact (bounds ((n:ℤ) • c)).mp (by rw [map_zsmul,natCast_zsmul,hx])
  exact EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary hd ha
    (show 1 + 1 + 1 = 2 + 1 from rfl) (φ := (n:ℤ) • η) (by rw [map_smul,hη,smul_zero]) hp

theorem duality : Duality_Stmt := by
  intro X _ _ _ ν hν n x hx
  obtain ⟨z,rfl⟩ := onto x
  obtain ⟨hX,hB,hd,hgen⟩ := hν
  have hm : (D X).boundary 2 ν ∈ twistedWithin ℤ (manifoldBoundary 3 X) 2 := by
    rw [hd]; exact zero_mem _
  have ha := (D (↥(Set.univ : Set X))).capTheory_isAcyclicOn_univ_of_isLocalGenerator hX
    isOpen_univ hm (fun y _ => by rw [hB]; exact hgen y)
  obtain ⟨η,hη,hc⟩ := EdgeTwist.exists_cap_sub_eq_boundary hd ha
    (show 2 + (0+1) = 2+1 from rfl) hB (show (D X).boundary 0 z.val = 0 from z.prop)
  let c : Cycles X := ⟨capOne η ν, capCycle hd hη⟩
  have he : cls c = cls z := sub_eq_zero.mp
    ((map_sub cls c z).symm.trans ((bounds (c-z)).mpr hc))
  obtain ⟨g,hg⟩ := primitive ⟨hX,hB,hd,hgen⟩ hη c rfl (he.symm ▸ hx : n • cls c = 0)
  exact ⟨g,η,hη,hg,c,rfl,he⟩

lemma value_add (n : ℕ) (f : co X 1) (a b : TwistedChains X ℤ 1) :
    value n f (a+b) = value n f a + value n f b := by
  unfold value
  rw [map_add,Int.cast_add,add_div]
  rfl

lemma value_congr {ν : TwistedChains X ℤ 3} {f : co X 1} {x : H₁ X}
    (hn : 0 < n) (hf : Dual ν n x f) {a b : Cycles X} (h : cls a = cls b) :
    value n f a.val = value n f b.val := by
  obtain ⟨η,-,hη,-⟩ := hf
  obtain ⟨w,hw⟩ := (bounds (a-b)).mp (by rw [map_sub,h,sub_self])
  have he := (D X).linearCombination_boundary (k := 1) f w
  rw [hw,hη,Submodule.coe_sub,map_sub] at he
  have hs : linearCombination ℤ ((n:ℤ) • η) w = (n:ℤ) * linearCombination ℤ η w := by
    simp only [linearCombination_apply,sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs] at he
  have he' : (linearCombination ℤ f a.val : ℤ) - (linearCombination ℤ f b.val : ℤ) =
      (n : ℤ) * linearCombination ℤ η w := he
  have hr : ((linearCombination ℤ f a.val : ℤ) : ℚ) - (linearCombination ℤ f b.val : ℤ) =
      (n:ℚ) * (linearCombination ℤ η w : ℤ) := by exact_mod_cast he'
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
    ⟨-linearCombination ℤ η w, ?_⟩)
  rw [zsmul_eq_mul,Int.cast_neg,mul_one]
  field_simp
  linarith

lemma swap {ν : TwistedChains X ℤ 3} (hd : (D X).boundary 2 ν = 0)
    (hn : 0 < n) (hm : 0 < m) {f g : co X 1} {x y : H₁ X}
    (hf : Dual ν n x f) (hg : Dual ν m y g)
    (a b : Cycles X) (ha : cls a = x) (hb : cls b = y) : value n f b.val = value m g a.val := by
  obtain ⟨η,hη,hf',c,hc,hcx⟩ := hf
  obtain ⟨ξ,hξ,hg',d,hd',hdy⟩ := hg
  rw [value_congr hn (show Dual ν n x f from ⟨η,hη,hf',c,hc,hcx⟩) (hb.trans hdy.symm),
    value_congr hm (show Dual ν m y g from ⟨ξ,hξ,hg',d,hd',hdy⟩) (ha.trans hcx.symm),
    hc,hd']
  exact exchange X ν hd n m hn hm f g η ξ hf' hg'

theorem linking : Linking_Stmt := by
  intro X _ _ _ ν hν A _ _ i
  let k := Nat.card A
  have hk : 0 < k := Nat.card_pos
  choose c hc using fun x => onto (i x)
  choose f hf using fun x => duality X ν hν k (i x) (by rw [← map_nsmul]; simp [k])
  let b := fun x y => value k (f x) (c y).val
  have symm (x y : A) : b x y = b y x :=
    swap hν.2.2.1 hk hk (hf x) (hf y) _ _ (hc x) (hc y)
  have add (x y z : A) : b x (y+z) = b x y + b x z := by
    have hc' : cls (c (y+z)) = cls (c y + c z) := by rw [hc,map_add,map_add,hc,hc]
    exact (value_congr hk (hf x) hc').trans (value_add _ _ _ _)
  let l : A →+ A →+ QZ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (b x) (add x)) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    change b (x+y) z = b x z + b y z
    rw [symm,add,symm z x,symm z y])
  refine ⟨l,⟨onto,fun x => ⟨f x,hf x⟩,?_⟩,symm,?_⟩
  · intro x y n hn g hg a ha
    exact (symm x y).trans (swap hν.2.2.1 hk hn (hf y) hg _ _ ha (hc x))
  · intro p hp
    exact AddMonoidHom.ext fun x => AddMonoidHom.ext fun y =>
      hp.2.2 x y k hk (f x) (hf x) _ (hc y)

end Frontier.Portfolio08Link
