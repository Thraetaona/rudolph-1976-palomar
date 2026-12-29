module

public import Frontier.RudolphSew10.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
namespace Frontier.RudolphSew10
variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Finite B]
  {γ : B → C(Circle,S)} {h : C(S,R)} {k : B → C(Disc,R)} {f : C(Space γ,R)}

omit [CompactSpace S] [T2Space S] in
theorem opened (H : Sews γ h k) (a : ∀ x, f (base γ x) = h x)
    (d : ∀ b z, f (fill γ b z) = k b z) : IsOpenMap f := by
  intro U o
  have stem : range h \ f '' U = range h \ h '' (base γ ⁻¹' U) := by
    ext y
    refine and_congr_right fun m => not_congr ⟨?_,?_⟩
    · rintro ⟨⟨x|⟨b,z⟩⟩,hx,rfl⟩
      · exact ⟨x,hx,(a x).symm⟩
      change f (disk γ b z) ∈ range h at m
      rw [← fillCore,d] at m
      exact (H.apart b z m).elim
    rintro ⟨x,hx,rfl⟩
    exact ⟨base γ x,hx,a x⟩
  have discs (b : B) : range (k b) \ f '' U =
      range (k b) ∩ ⋂ c, ⋂ (_ : range (k c) = range (k b)),
        (range (k c) \ k c '' (fill γ c ⁻¹' U)) := by
    ext y
    refine and_congr_right fun m => ?_
    constructor
    · intro e
      refine mem_iInter.mpr fun c => mem_iInter.mpr fun same => ⟨same.symm ▸ m,?_⟩
      rintro ⟨z,hz,rfl⟩
      exact e ⟨fill γ c z,hz,d c z⟩
    intro e
    rintro ⟨⟨x|⟨c,z⟩⟩,hx,rfl⟩
    · change f (base γ x) ∈ range (k b) at m
      rw [a] at m
      obtain ⟨c,z,hz,same⟩ := H.full b x m
      exact (mem_iInter.mp (mem_iInter.mp e c) same).2
        ⟨edge z,by change fill γ c (edge z) ∈ U; rwa [fillEdge,hz],
          by rw [H.boundary,hz];exact (a x).symm⟩
    change f (disk γ c z) ∈ range (k b) at m
    rw [← fillCore,d] at m
    have same := H.meet c b _ (mem_range_self _) m
    exact (mem_iInter.mp (mem_iInter.mp e c) same).2
      ⟨includeCore z,by change fill γ c (includeCore z) ∈ U; rwa [fillCore],
       by rw [← d,fillCore]; rfl⟩
  have all' : (f '' U)ᶜ = (range h \ f '' U) ∪ ⋃ b, range (k b) \ f '' U := by
    ext y
    constructor
    · intro m
      rcases H.union y with hy|⟨b,hb⟩
      · exact Or.inl ⟨hy,m⟩
      exact Or.inr (mem_iUnion.mpr ⟨b,hb,m⟩)
    rintro (⟨_,e⟩|e)
    · exact e
    obtain ⟨_,_,e⟩ := mem_iUnion.mp e
    exact e
  apply isClosed_compl_iff.mp
  rw [all',stem]
  refine (H.stem.relative _ (o.preimage (closes γ).continuous)).union
    (isClosed_iUnion_of_finite fun b => ?_)
  rw [discs]
  let _ := compact
  exact (isCompact_range (k b).continuous).isClosed.inter
    (isClosed_iInter fun c => isClosed_iInter fun _ =>
       (H.disks c).relative _ (o.preimage (cont γ c)))

omit [CompactSpace S] in
theorem nearBase (H : Sews γ h k) (a₁ : ∀ x, f (base γ x) = h x)
    (d : ∀ b z, f (fill γ b z) = k b z) (a : S) (m₁ : f (base γ a) ∈ ordinary) :
    ∃ W, IsOpen W ∧ base γ a ∈ W ∧ InjOn f W := by
  let _ := (RudolphHaus7.haus γ).2
  let _ := compact
  rw [a₁] at m₁
  obtain ⟨E,oE,ha,iE⟩ := H.stem.separates a m₁
  have sep (b : B) : ∃ V : Set Disc, IsOpen V ∧ InjOn (k b) V ∧
      (∀ z, γ b z = a → edge z ∈ V) ∧ (∀ _ : V.Nonempty, a ∈ range (γ b)) := by
    by_cases m : a ∈ range (γ b)
    · obtain ⟨z,rfl⟩ := m
      obtain ⟨V,o,hz,inj⟩ := (H.disks b).separates (edge z) (by rwa [H.boundary])
      refine ⟨V,o,inj,?_,fun _ => mem_range_self z⟩
      intro t ht
      have eq : (b,t) = (b,z) := H.joint ht
      rwa [show t = z from congrArg Prod.snd eq]
    refine ⟨∅,isOpen_empty,injOn_empty _,fun z hz => (m ⟨z,hz⟩).elim,?_⟩
    rintro ⟨_,h⟩;exact h.elim
  choose V op inj inc hit using sep
  let W := (base γ '' Eᶜ ∪ ⋃ b, fill γ b '' (V b)ᶜ)ᶜ
  have o : IsOpen W := ((closes γ).isClosedMap _ oE.isClosed_compl |>.union
    (isClosed_iUnion_of_finite fun b => (cont γ b).isClosedMap _ (op b).isClosed_compl)).isOpen_compl
  have bm (x : S) (hx : base γ x ∈ W) : x ∈ E := by
    by_contra bad
    exact hx (Or.inl ⟨x,bad,rfl⟩)
  have dm (b : B) (z : Core) (hz : disk γ b z ∈ W) : includeCore z ∈ V b := by
    by_contra bad
    exact hz (Or.inr (mem_iUnion.mpr ⟨b,_,bad,fillCore _ z⟩))
  have body (b z) : f (disk γ b z) = k b (includeCore z) := by rw [← fillCore,d]
  refine ⟨W,o,?_,?_⟩
  · rintro (⟨x,hx,q⟩|m)
    · exact hx ((show x = a from (closes γ).injective q).symm ▸ ha)
    obtain ⟨b,z,hz,q⟩ := mem_iUnion.mp m
    unfold fill at q
    split at q
    · cases q
    next k => exact hz (inc b (polar z k) ((closes γ).injective q))
  rintro ⟨x|⟨b,z⟩⟩ hx ⟨y|⟨c,t⟩⟩ hy q
  · exact congrArg (base γ) (iE (bm _ hx) (bm _ hy) ((a₁ x).symm.trans (q.trans (a₁ y))))
  · exact (H.apart c t ⟨x,(a₁ x).symm.trans (q.trans (body c t))⟩).elim
  · exact (H.apart b z ⟨y,(a₁ y).symm.trans (q.symm.trans (body b z))⟩).elim
  have hz := dm b z hx
  have ht := dm c t hy
  obtain ⟨u,hu⟩ := hit b ⟨_,hz⟩
  obtain ⟨v,hv⟩ := hit c ⟨_,ht⟩
  have bc : b = c := congrArg Prod.fst (show (b,u) = (c,v) from H.joint (hu.trans hv.symm))
  subst c
  have ee := inj b hz ht ((body b z).symm.trans (q.trans (body b t)))
  exact congrArg (disk γ b) (Subtype.ext (congrArg (fun z : Disc => z.val) ee))

theorem sew : Sew_Stmt := by
  intro S B _ _ _ _ γ h k H
  let _ := (RudolphHaus7.haus γ).2
  let _ := (glued γ).2.2.2
  obtain ⟨f,a,d,fin,inv⟩ := RudolphTiles8Glue.cap (γ := γ) (Homeomorph.refl _) h k
    H.stem.finite (fun b => (H.disks b).finite) H.boundary
    (fun x => ⟨x,rfl,rfl⟩) (fun b z => ⟨b,z,rfl,rfl⟩)
  have op := opened H a d
  refine ⟨f,⟨?_,fin,?_,inv⟩,op,a,d⟩
  · intro y
    rcases H.union y with ⟨x,rfl⟩|⟨b,z,rfl⟩
    · exact ⟨_,a x⟩
    exact ⟨_,d b z⟩
  apply IsCoveringMapOn.of_isLocalHomeomorphOn f.continuous
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have sep : ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn f W := by
    rcases x with ⟨x|⟨b,z⟩⟩
    · exact nearBase H a d x hx
    have body (t) : f (disk γ b t) = k b (includeCore t) := by rw [← fillCore,d]
    obtain ⟨V,o,m,i⟩ := (H.disks b).separates (includeCore z) (by rw [← body];exact hx)
    refine ⟨disk γ b '' (includeCore ⁻¹' V),(chart γ b).isOpenMap _
      (o.preimage (by unfold includeCore;fun_prop)),⟨z,m,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ q
    rw [body,body] at q
    exact congrArg (disk γ b) (Subtype.ext (congrArg (fun z : Disc => z.val) (i hu hv q)))
  obtain ⟨W,o,m,i⟩ := sep
  exact ⟨W,o.mem_nhds m,.of_continuous_injective_isOpenMap
    (f.continuous.comp continuous_subtype_val)
    (fun a b q => Subtype.ext (i a.property b.property q)) (op.domRestrict o)⟩

end Frontier.RudolphSew10
end
