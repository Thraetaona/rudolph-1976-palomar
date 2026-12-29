module

public import Frontier.RudolphZZZStep.Statements
public import Frontier.RudolphZZZCochainCover.Proofs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStep
open Frontier.RudolphSingular Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
open scoped unitInterval

noncomputable section
variable {X k J : Type} [TopologicalSpace X] [TopologicalSpace J] [Field k] {A : Set X}
local notation "C₂" A:arg => RudolphCochainCover.Rel A Δ2

private theorem cutgen (h : X → ℝ) (z : Cochains k (C₂ A)) (a : Tri X) :
    cut h z (gen k A a) = step k h (a ⟨(0,0),le_rfl⟩) * z (gen k A a) := by
  by_cases ha : ∀ t, a t ∈ A
  · rw [gen,dite_eq_left ha,map_zero,map_zero,mul_zero]
  · rw [gen,dite_eq_right ha]
    simp [cut,val]

private theorem firstgen (h : X → ℝ) (g : Cochains k (RudolphCochainCover.Rel A I)) (a : Tri X) :
    first h g (gen k A a) = (step k h (a ⟨(1,0),bot_le⟩) - step k h (a ⟨(0,0),le_rfl⟩)) *
      g (gen k A (e12 a)) := by
  by_cases ha : ∀ t, a t ∈ A
  · have hb : ∀ t, e12 a t ∈ A := fun _ => ha _
    rw [gen,dite_eq_left ha,map_zero,gen,dite_eq_left hb,map_zero,mul_zero]
  · rw [gen,dite_eq_right ha]
    simp [first]

private theorem face (z : Cochains k (RudolphCochainCover.Rel A I)) (a : Tri X) :
    z (rel2 k A (gen k A a)) =
      z (gen k A (e01 a)) + z (gen k A (e12 a)) - z (gen k A (e02 a)) := by
  by_cases ha : ∀ t, a t ∈ A
  · have h1 : ∀ t, e01 a t ∈ A := fun _ => ha _
    have h2 : ∀ t, e12 a t ∈ A := fun _ => ha _
    have h3 : ∀ t, e02 a t ∈ A := fun _ => ha _
    simp [gen,ha,h1,h2,h3]
  · rw [gen,dite_eq_right ha]
    simp [rel2]

private theorem step_eq (h : X → ℝ) (hc : Continuous h)
    (p : Edge X) (hp : ∀ t, p t ∉ zeroSet h) : step k h (p 1) = step k h (p 0) := by
  have hv := hc.comp p.continuous
  have b : 0 ≤ h (p 1) ↔ 0 ≤ h (p 0) := by
    constructor
    · intro ht
      by_contra! hn
      obtain ⟨t,eq⟩ := intermediate_value_univ 0 1 hv (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le,ht⟩)
      exact hp t eq
    · intro ht
      by_contra! hn
      obtain ⟨t,eq⟩ := intermediate_value_univ 1 0 hv (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le,ht⟩)
      exact hp t eq
  simp only [step,b]

private theorem ext {z w : Cochains k (RudolphCochainCover.Rel A J)}
    (hv : ∀ i, val z i = val w i) : z = w := by
  apply Finsupp.lhom_ext
  intro i a
  rw [show Finsupp.single i a = a • Finsupp.single i (1:k) from by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul]
  exact congrArg (a • ·) (hv i)

private theorem eval3 (z : Cochains k (C₂ A)) (a : RudolphCochainCover.Rel A Δ3) :
    val (cob k A z) a = z (gen k A (f0 a.val)) - z (gen k A (f1 a.val)) +
      z (gen k A (f2 a.val)) - z (gen k A (f3 a.val)) := by
  simp [val,cob,rel3]

private theorem product_rule (h : X → ℝ) (g : Cochains k (RudolphCochainCover.Rel A I)) :
    cob k A (first h g) = -second h (g.comp (rel2 k A)) := by
  apply ext
  intro a
  rw [eval3,firstgen,firstgen,firstgen,firstgen]
  let u := fun i : Δ3 => step k h (a.val i)
  let x := u ⟨(0,0,0),le_rfl,le_rfl⟩
  let y := u ⟨(1,0,0),le_rfl,bot_le⟩
  let z := u ⟨(1,1,0),bot_le,le_rfl⟩
  let v := fun f => g (gen k A f)
  let i := v (e01 (f0 a.val))
  let j := v (e12 (f0 a.val))
  let l := v (e02 (f0 a.val))
  have hr : val (-second h (g.comp (rel2 k A))) a = -((y-x)*(i+j-l)) := by
    simp [val,second,face,x,y,u,i,j,l,v]
  rw [hr]
  change (z-y)*j - (z-x)*j + (y-x)*l - (y-x)*i = -((y-x)*(i+j-l))
  ring

private theorem cut_rule (h : X → ℝ) (z : Cochains k (C₂ A)) (hz : cob k A z = 0) :
    cob k A (cut h z) = second h z := by
  apply ext
  intro a
  have hz' := eval3 z a
  rw [hz,show val (0 : Cochains k (RudolphCochainCover.Rel A Δ3)) a = 0 from rfl] at hz'
  rw [eval3,cutgen,cutgen,cutgen,cutgen]
  let x := step k h (a.val ⟨(0,0,0),le_rfl,le_rfl⟩)
  let y := step k h (a.val ⟨(1,0,0),le_rfl,bot_le⟩)
  let v := fun f => z (gen k A f)
  have hr : val (second h z) a = (y-x)*v (f0 a.val) := by simp [val,second,x,y,v]
  rw [hr]
  change y*v (f0 a.val) - x*v (f1 a.val) + x*v (f2 a.val) - x*v (f3 a.val) = _
  change 0 = v (f0 a.val) - v (f1 a.val) + v (f2 a.val) - v (f3 a.val) at hz'
  linear_combination -x * hz'

theorem product : Product_Stmt := by
  intro k X _ _ A h hc
  constructor
  · intro g
    refine ⟨fun f hf => ?_,product_rule h g⟩
    rw [firstgen,show step k h (f ⟨(1,0),bot_le⟩) = step k h (f ⟨(0,0),le_rfl⟩) from
      step_eq h hc (e01 f) (fun _ => hf _),sub_self,zero_mul]
  · intro z
    refine ⟨fun f hf => ?_,cut_rule h z⟩
    by_cases ha : ∀ t, f t ∈ A
    · rw [gen,dite_eq_left ha,map_zero]
    rw [gen,dite_eq_right ha]
    have he : step k h (f ⟨(1,0,0),le_rfl,bot_le⟩) =
        step k h (f ⟨(0,0,0),le_rfl,le_rfl⟩) :=
      step_eq h hc (e01 (f3 f)) (fun _ => hf _)
    simp [second,he]

/-- Measure on the entire simplex. A simplex crossing the step might start
arbitrarily far down, even when the zero slice consists of just one point. -/
private theorem heights (A : Set X) (h : X → ℝ) (hc : Continuous h)
    (d : X ≃ₜ X) (hd : ∀ x, d x ∈ A ↔ x ∈ A) (he : ∀ x, h (d x) = h x - 1) :
    ∃ H : (C₂ A) → ℤ, (∀ a, H (translate A d hd Δ2 a) = H a - 1) ∧
      ∀ a t, ⌊h (a.val t)⌋ ≤ H a := by
  have : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
    ((isClosed_le (continuous_snd (X := I) (Y := I)) continuous_fst).isCompact)
  have hex (a : C₂ A) : ∃ t, ∀ s, h (a.val s) ≤ h (a.val t) := by
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn
      ⟨(⟨(0,0),le_rfl⟩ : Δ2),Set.mem_univ _⟩ (hc.comp a.val.continuous).continuousOn
    exact ⟨t,fun s => ht (Set.mem_univ s)⟩
  choose u hu using hex
  refine ⟨fun a => ⌊h (a.val (u a))⌋,fun a => ?_,fun a t => Int.floor_mono (hu a t)⟩
  let b := translate A d hd Δ2 a
  have le (s : Δ2) : h (b.val s) = h (a.val s) - 1 := he _
  have h₁ := hu b (u a)
  rw [le,le] at h₁
  have h₂ : h (b.val (u b)) = h (a.val (u a)) - 1 := by
    rw [le]
    linarith [hu a (u b)]
  exact (congrArg Int.floor h₂).trans (Int.floor_sub_one _)

private theorem low [FiniteDimensional k (Homology (rel2 k A) (rel3 k A))]
    (h : X → ℝ) (hc : Continuous h) (d : X ≃ₜ X) (hd : ∀ x, d x ∈ A ↔ x ∈ A)
    (he : ∀ x, h (d x) = h x - 1) (K : Set X) (hk : IsCompact K)
    (z : Cochains k (C₂ A)) (hz : cob k A z = 0)
    (hs : ∀ a : C₂ A, (∀ t, a.val t ∉ K) → (∀ t, h (a.val t) < 0) → val z a = 0) :
    ∃ g : Cochains k (RudolphCochainCover.Rel A I), z = g.comp (rel2 k A) := by
  obtain ⟨H,hd',hm⟩ := heights A h hc d hd he
  obtain ⟨b,hb⟩ := (hk.image hc).bddBelow
  have hs' : z ∈ side k H := by
    refine ⟨min ⌊b⌋ 0,fun a ha => ?_⟩
    apply hs
    · intro t ht
      exact (lt_of_lt_of_le ha (min_le_left _ _)).not_ge
        (le_trans (Int.floor_mono (hb ⟨_,ht,rfl⟩)) (hm a t))
    · intro t
      have hh := Int.floor_lt.mp (lt_of_le_of_lt (hm a t) (lt_of_lt_of_le ha (min_le_right _ _)))
      simpa using hh
  let u : Cochains k (RudolphCochainCover.Rel A I) →ₗ[k] Cochains k (C₂ A) :=
    {toFun g := g.comp (rel2 k A), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let read := (LinearMap.range u).mkQ
  have hx (w : Cochains k (C₂ A)) (_ : cob k A w = 0) :
      read w = 0 ↔ ∃ g : Cochains k (RudolphCochainCover.Rel A I), w = g.comp (rel2 k A) := by
    change read w = 0 ↔ ∃ g, w = u g
    rw [show read = (LinearMap.range u).mkQ by rfl]
    exact (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun _ => eq_comm)
  have H' := deck k X _ A d hd read hx
  obtain ⟨a,_⟩ := tests _ _ _ _ _ H H' hd'
  exact (hx z hz).mp (RudolphZEnds.escape _ _ _ a z hs' hz)

theorem detect : Detect_Stmt := by
  intro k X _ _ A _ d hd h hc hk he z hz
  obtain ⟨hg,ha⟩ := product k X A h hc
  constructor
  · rintro ⟨K,u,hK,hu,eq⟩
    have ev (a : C₂ A) (e : ∀ t, a.val t ∉ K) : val u a = 0 := by
      have t := hu a.val e
      rw [gen,dite_eq_right a.property] at t
      exact t
    have hc' : cob k A (cut h z - u) = 0 := by
      rw [map_sub,(ha z).2 hz,eq,sub_self]
    have pos (a : C₂ A) (e : ∀ t, a.val t ∉ K) (t : ∀ s, h (a.val s) < 0) :
        val (cut h z - u) a = 0 := by
      change val (cut h z) a - val u a = 0
      rw [ev a e,sub_zero]
      simp [val,cut,step,not_le.mpr (t ⟨(0,0),le_rfl⟩)]
    have neg (a : C₂ A) (e : ∀ t, a.val t ∉ K) (t : ∀ s, (-h) (a.val s) < 0) :
        val (cut h z - u - z) a = 0 := by
      change val (cut h z) a - val u a - val z a = 0
      have hp : 0 ≤ h (a.val ⟨(0,0),le_rfl⟩) := le_of_lt (neg_neg_iff_pos.mp (t _))
      rw [ev a e,sub_zero]
      simp [val,cut,step,hp]
    obtain ⟨g,eg⟩ := low h hc d hd he K hK _ hc' pos
    have hd' (x : X) : d.symm x ∈ A ↔ x ∈ A := by simpa using (hd (d.symm x)).symm
    have he' (x : X) : (-h) (d.symm x) = (-h) x - 1 := by
      have e := he (d.symm x)
      rw [d.apply_symm_apply] at e
      simp only [Pi.neg_apply]
      linarith
    obtain ⟨f,ef⟩ := low (-h) hc.neg d.symm hd' he' K hK _
      (by rw [map_sub,hc',hz,sub_zero]) neg
    refine ⟨g-f,?_⟩
    change z = g.comp (rel2 k A) - f.comp (rel2 k A)
    rw [← eg,← ef,sub_sub_cancel]
  · rintro ⟨g,rfl⟩
    refine ⟨zeroSet h,-first h g,hk,fun f hf => ?_,?_⟩
    · rw [LinearMap.neg_apply,(hg g).1 f hf,neg_zero]
    · rw [map_neg,(hg g).2,neg_neg]

end
end Frontier.RudolphStep
