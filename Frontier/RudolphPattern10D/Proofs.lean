module

public import Frontier.RudolphPattern10D.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
  Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookSatellite Frontier.RudolphWide9
open scoped Classical ComplexConjugate

namespace Frontier.RudolphPattern10D
open Frontier.RudolphPattern10A
open Frontier.RudolphPattern10B Frontier.RudolphBookBasis Frontier.RudolphSmooth
open Frontier.RudolphCaps5Glue
open Frontier.RudolphPattern10C Frontier.RudolphPanel9

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)}

omit [TopologicalSpace X] in
theorem at_unique (j : Function.Injective J) {x x' : X} {z : E}
    (h : At J H x z) (h' : At J H x' z) : x = x' := by
  obtain ⟨w,e,h⟩ := h
  obtain ⟨w',e',h'⟩ := h'
  exact j (h.trans ((congrArg H (Subtype.ext (e.trans e'.symm))).trans h'.symm))

omit [TopologicalSpace X] in
theorem at_value (i : Function.Injective H) {x : X} {z z' : E}
    (h : At J H x z) (h' : At J H x z') : z = z' := by
  obtain ⟨w,e,h⟩ := h
  obtain ⟨w',e',h'⟩ := h'
  exact e.symm.trans ((congrArg Subtype.val (i (h.symm.trans h'))).trans e')

theorem draw (j : IsEmbedding J) {W : Type} [TopologicalSpace W] {f : W → E}
    (c : Continuous f) (a : ∀ x, Appears J H A (f x)) :
    ∃ h : C(W,↥A), ∀ x, At J H (h x).val (f x) := by
  choose h w ew eh using a
  have cw : Continuous w := continuous_induced_rng.mpr (by
    change Continuous fun x => (w x).val
    simp only [ew]
    exact c)
  have ch : Continuous h := continuous_induced_rng.mpr (j.isInducing.continuous_iff.mpr (by
    change Continuous fun x => J (h x).val
    simp only [eh]
    exact H.continuous.comp cw))
  exact ⟨⟨h,ch⟩,fun x => ⟨w x,ew x,eh x⟩⟩

theorem panel (j : IsEmbedding J) (i : Function.Injective H)
    {T : Chart} (sp : Split T s p q)
    (a : ∀ x ∈ sheet (extent s) p q u, Appears J H A (resize T s x)) :
    ∃ h : C(↥(sheet (extent s) p q u),↥A), Function.Injective h ∧
      ∀ x, At J H (h x).val (resize T s x.val) := by
  have ct := sp.2.2.1
  have c : Continuous fun x : ↥(sheet (extent s) p q u) => resize T s x.val :=
    (continuousOn_iff_continuous_domRestrict.mp ct.cont).comp
      (continuous_subtype_val.subtype_mk fun x => x.property.1.1)
  obtain ⟨h,eh⟩ := draw j c (fun x => a _ x.property)
  refine ⟨h,?_,eh⟩
  intro x y e
  have e' := eh x
  rw [e] at e'
  exact Subtype.ext (ct.inj x.property.1.1 y.property.1.1 (at_value i e' (eh y)))

theorem glueMap {S K Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    {γ : K → C(Circle,S)} (h : C(S,Z)) (k : K → C(Disc,Z))
    (rim : ∀ b z, k b (edge z) = h (γ b z)) :
    ∃ e : C(Space γ,Z), (∀ x, e (base γ x) = h x) ∧ ∀ b z, e (fill γ b z) = k b z := by
  let F : Space γ → Z := fun x => Sum.elim h (fun q => k q.1 (includeCore q.2)) x.val
  have fe (b z) : F (fill γ b z) = k b z := by
    rw [RudolphCaps5Glue.fill]
    split
    · rfl
    next hz => exact (rim b (polar z hz)).symm
  have c : Continuous F := by
    rw [(quotient γ).continuous_iff,continuous_sum_dom]
    refine ⟨h.continuous,continuous_sigma_iff.mpr ?_⟩
    intro b
    change Continuous fun z => F (fill γ b z)
    simp only [fe]
    exact (k b).continuous
  exact ⟨⟨F,c⟩,fun _ => rfl,fe⟩

theorem later : Later_Stmt := by
  intro X Y B _ _ D A p q s u J H δ j i T hs sp σ γ g₀ g₁ m a c ci ne na nb
  obtain ⟨h,hi,eh⟩ := panel j i sp m
  let d : Option (Roots p u) → B := (Option.elim · a c)
  have di : Function.Injective d := by
    rintro (_|b) (_|b') e
    · rfl
    · exact (ne b' e).elim
    · exact (ne b e.symm).elim
    exact congrArg some (ci e)
  have rims (k z) : δ (d k) z = h (γ k z) := by
    refine Subtype.ext (at_unique j.injective ?_ (eh _))
    cases k with
    | none =>
      rw [g₀]
      exact na z
    | some b =>
      rw [g₁,scale sp.1 hs]
      exact nb b z
  obtain ⟨e,be,fe⟩ := glueMap (γ:=γ)
    ⟨fun x => base δ (h x),(closes δ).continuous.comp h.continuous⟩
    (fun k => ⟨fill δ (d k),RudolphCaps5Glue.cont _ _⟩) (by
      intro k z
      exact (fillEdge (d k) z).trans (congrArg (base δ) (rims k z)))
  have f (k z) : e (RudolphCaps5Glue.disk γ k z) = RudolphCaps5Glue.disk δ (d k) z := by
    rw [← fillCore,fe]; exact fillCore _ _
  have b (x) : e (base γ x) = base δ (h x) := be x
  refine ⟨e,⟨?_,fun x => ⟨h x,b x,eh x⟩,fe none,g₀⟩,fun w => fe (some w)⟩
  rintro ⟨x|⟨k,z⟩⟩ ⟨y|⟨k',w⟩⟩ eq
  · exact congrArg (base γ) (hi ((closes δ).injective ((b x).symm.trans (eq.trans (b y)))))
  · cases (b x).symm.trans (eq.trans (f k' w))
  · cases (f k z).symm.trans (eq.trans (b y))
  obtain ⟨e₁,e₂⟩ := RudolphCaps5Glue.inject ((f k z).symm.trans (eq.trans (f k' w)))
  rw [di e₁,e₂]

theorem disjoint (sp : Split initial s p q) (σ : Bool) (b : Circle)
    (x : ↥(sheet (extent s) p q u)) (z : Core) :
    resize initial s x.val ≠ start σ b (includeCore z) := by
  intro e
  have y : x.val ∈ layer (extent s) p q :=
    ⟨x.property.1.1,le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) x.property.1.2⟩
  have h := inside σ b (includeCore z)
  have hx := (sp.2.2.2.2.1 x.val y).mp (by rw [e]; exact h.1)
  have k : ‖(start σ b (includeCore z)).2‖ = 1/4 := by
    rw [← e]
    change ‖s * x.val.2‖ = _
    rw [norm_mul,hx,extent,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr sp.1)]
  exact z.property.ne (h.2.2.mp k)

theorem first : First_Stmt := by
  intro X Y B _ _ D A p q s u J H δ j i hs sp σ γ g₀ g₁ m a na nd
  obtain ⟨h,hi,eh⟩ := panel j i sp m
  have contb (b : Roots p u) : Continuous (start σ (direction s*b.val)) :=
    (contStart σ).comp (continuous_const.prodMk continuous_id)
  choose d ed using fun b => draw j (contb b) (nd b)
  let k : Option (Roots p u) → C(Disc,Space δ) := fun o =>
    o.elim ⟨fill δ a,RudolphCaps5Glue.cont _ _⟩
      (fun b => ⟨fun z => base δ (d b z),(closes δ).continuous.comp (d b).continuous⟩)
  have rims (o z) : k o (edge z) = base δ (h (γ o z)) := by
    cases o with
    | none =>
      refine (fillEdge a z).trans (congrArg (base δ) (Subtype.ext (at_unique j.injective ?_ (eh _))))
      rw [g₀]; exact na z
    | some b =>
      refine congrArg (base δ) (Subtype.ext (at_unique j.injective ?_ (eh _)))
      rw [g₁,scale sp.1 hs,← startEdge]
      exact ed b (edge z)
  obtain ⟨e,be,fe⟩ := glueMap (γ:=γ)
    ⟨fun x => base δ (h x),(closes δ).continuous.comp h.continuous⟩ k rims
  have f (z) : e (RudolphCaps5Glue.disk γ none z) = RudolphCaps5Glue.disk δ a z := by
    rw [← fillCore,fe]; exact fillCore _ _
  have g (b z) : e (RudolphCaps5Glue.disk γ (some b) z) = base δ (d b (includeCore z)) := by
    rw [← fillCore,fe]; rfl
  have b (x) : e (base γ x) = base δ (h x) := be x
  have sep (x b z) : base δ (h x) ≠ base δ (d b (includeCore z)) := by
    intro eq
    have ph := eh x
    rw [(closes δ).injective eq] at ph
    exact disjoint sp σ _ x z (at_value i ph (ed b _))
  refine ⟨e,⟨?_,fun x => ⟨h x,b x,eh x⟩,fe none,g₀⟩,fun b z => ⟨d b z,fe (some b) z,ed b z⟩⟩
  rintro ⟨x|⟨_|b₁,z⟩⟩ ⟨y|⟨_|b₂,w⟩⟩ eq
  · exact congrArg (base γ) (hi ((closes δ).injective ((b x).symm.trans (eq.trans (b y)))))
  · cases (b x).symm.trans (eq.trans (f w))
  · exact (sep _ _ _ ((b x).symm.trans (eq.trans (g b₂ w)))).elim
  · cases (f z).symm.trans (eq.trans (b y))
  · rw [(RudolphCaps5Glue.inject ((f z).symm.trans (eq.trans (f w)))).2]
  · cases (f z).symm.trans (eq.trans (g b₂ w))
  · exact (sep _ _ _ ((b y).symm.trans (eq.symm.trans (g b₁ z)))).elim
  · cases (g b₁ z).symm.trans (eq.trans (f w))
  have e' := (closes δ).injective ((g b₁ z).symm.trans (eq.trans (g b₂ w)))
  have p' := ed b₁ (includeCore z)
  rw [e'] at p'
  have v := at_value i p' (ed b₂ _)
  obtain ⟨l,hl,_⟩ := (initialDisks σ).1
  have le : l (direction s*b₁.val,includeCore z) = l (direction s*b₂.val,includeCore w) :=
    Subtype.ext (by rw [hl,hl];exact v)
  obtain ⟨lb,lz⟩ := Prod.mk.inj (l.injective le)
  have eb : b₁ = b₂ := Subtype.ext (mul_left_cancel lb)
  have ez : z = w := Subtype.ext (congrArg (fun x : Disc => x.val) lz)
  rw [eb,ez]

end Frontier.RudolphPattern10D
end
