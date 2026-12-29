module

public import Frontier.RudolphRepresent.Statements
public import Frontier.RudolphStraighten.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRepresent
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphStraighten
  Frontier.RudolphSmall Frontier.RudolphFieldShift Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover FreeAddCommGroup Set Filter
open scoped unitInterval Topology
noncomputable section

variable {X Y A : Type} [MetricSpace X] [TopologicalSpace Y] [AddCommGroup A]

def side (J : Edge Y → C(I × I,Y)) : C₁ Y →+ C₂ Y := lift fun e =>
  of (⟨fun z => J e (z.val.1,z.val.2),by fun_prop⟩ : Tri Y) -
  of (⟨fun z => J e (z.val.2,z.val.1),by fun_prop⟩ : Tri Y)

/-- A simplex-wise prism, with a common choice on edges. -/
lemma single_prism (Q : C(Y,Y)) (J : Edge Y → C(I × I,Y))
    (a : Tri Y) (H : C(I × Δ2,Y))
    (h₀ : ∀ z, H (0,z) = Q (a z))
    (h₁ : ∀ t z, H (t,⟨(z,0),bot_le⟩) = J (e01 a) (t,z))
    (h₂ : ∀ t z, H (t,⟨(1,z),le_top⟩) = J (e12 a) (t,z))
    (h₃ : ∀ t z, H (t,⟨(z,z),le_rfl⟩) = J (e02 a) (t,z)) :
    ∃ c, boundary3 c = of (⟨fun z => H (1,z),by fun_prop⟩ : Tri Y) -
      of (Q.comp a) - side J (boundary2 (of a)) := by
  let H' : (Q.comp a).Homotopy (⟨fun z => H (1,z),by fun_prop⟩ : Tri Y) :=
    { toFun := H, continuous_toFun := H.continuous,
      map_zero_left := h₀, map_one_left := fun _ => rfl }
  let b := ContinuousMap.id Δ2
  have applyH (z) : H' z = H z := rfl
  have hs : prism₁ H' (boundary2 (of b)) = side J (boundary2 (of a)) := by
    simp only [boundary2,lift_apply_of,map_sub,map_add,prism₁,side,applyH,e01,e12,e02,b,
      ContinuousMap.id_apply,ContinuousMap.coe_mk,
      h₁,h₂,h₃]
  refine ⟨prism₂ H' (of b),?_⟩
  rw [prismLaw₂,hs]
  rfl

/-- Proving exactness on sufficiently small triangles suffices. The
compression prism runs from the original chain to its compact image.
The local prism then goes from that image to a lift of a finite model. -/
lemma local_primitive {p : C(Y,X)} {S : Set (Tri X)} (h : Straightens p S)
    (f : C₂ Y →+ A) (hf : ∀ c, f (boundary3 c) = 0)
    (hs : ∀ a : Tri Y, p.comp a ∈ S → f (of a) = 0) :
    ∃ (b : C(Y,X)) (δ : ℝ) (g : C₁ Y →+ A), 0 < δ ∧
      ∀ a, Tiny b δ a → f (of a) = g (boundary2 (of a)) := by
  obtain ⟨Q,δ,J,⟨H⟩,hδ,locality⟩ := h
  refine ⟨p.comp Q,δ,-f.comp (side J) - f.comp (prism₁ H),hδ,?_⟩
  intro a ha
  obtain ⟨L,start,fin,h₁,h₂,h₃⟩ := locality a ha
  obtain ⟨c,hc⟩ := single_prism Q J a L start h₁ h₂ h₃
  have h := hf (prism₂ H (of a) + c)
  rw [map_add,prismLaw₂,hc,
    show push₂ (ContinuousMap.id Y) (of a) = of a from rfl,
    show push₂ Q (of a) = of (Q.comp a) from rfl,
    map_add,map_sub,map_sub,map_sub,map_sub,hs _ fin] at h
  change f (of a) = -f (side J (boundary2 (of a))) - f (prism₁ H (boundary2 (of a)))
  calc
    _ = f (of a) + 0 := (add_zero _).symm
    _ = _ := by rw [← h]; abel

/-- Shrinking subdivisions in an arbitrarily fine metric test downstairs.
Every group appearing in the induction is a subgroup of actual chains. -/
lemma small (b : C(Y,X)) {δ : ℝ} (hδ : 0 < δ) (D : AddSubgroup (C₂ Y))
    (hD : ∀ a, Tiny b δ a → of a ∈ D) (c : C₂ Y) :
    ∀ᶠ n : ℕ in atTop, (end₂ ^ n) c ∈ D := by
  have aux (n : ℕ) (a : Tri Y)
      (ht : ∀ u v : Δ2, dist u v ≤ (1/2)^n → dist (b (a u)) (b (a v)) < δ) :
      (end₂ ^ n) (of a) ∈ D := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero,AddMonoid.End.one_apply]
      apply hD
      intro u v
      exact ht u v (by rw [pow_zero,twoDist]; exact max_le (bd ..) (bd ..))
    | succ n ih =>
      rw [pow_succ]
      apply shrinks₂ a (D.comap (end₂ ^ n))
      intro p hp
      apply ih
      intro u v huv
      exact ht (p u) (p v) (by rw [hp,pow_succ']; exact mul_le_mul_of_nonneg_left huv (by norm_num))
  induction c using FreeAddCommGroup.induction_on with
  | zero => exact Eventually.of_forall fun n => by rw [map_zero]; exact D.zero_mem
  | neg x hx =>
    filter_upwards [hx] with n hn
    rw [map_neg]; exact D.neg_mem hn
  | add x y hx hy =>
    filter_upwards [hx,hy] with n hn hm
    rw [map_add]; exact D.add_mem hn hm
  | of a =>
    let : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_snd continuous_fst).isCompact
    obtain ⟨ε,hε,sub⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (b.comp a).continuous) δ hδ
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    exact aux n a fun _ _ hu => sub (lt_of_le_of_lt hu hn)


/-- Back-propagation of a primitive through one dyadic subdivision. -/
def descend (f : C₂ Y →+ A) (g : C₁ Y →+ A) : ℕ → (C₁ Y →+ A)
  | 0 => g
  | n+1 => (descend f g n).comp d₁ - f.comp h₁

lemma eventually_primitive {p : C(Y,X)} {S : Set (Tri X)} (h : Straightens p S)
    (f : C₂ Y →+ A) (hf : ∀ c, f (boundary3 c) = 0)
    (hs : ∀ a : Tri Y, p.comp a ∈ S → f (of a) = 0) :
    ∃ G : ℕ → (C₁ Y →+ A), ∀ c, ∀ᶠ n in atTop, f c = G n (boundary2 c) := by
  obtain ⟨b,δ,g,hδ,hg⟩ := local_primitive h f hf hs
  let D := (f - g.comp boundary2).ker
  have mem (c : C₂ Y) : c ∈ D ↔ f c = g (boundary2 c) := sub_eq_zero
  have onTiny (a) (ha : Tiny b δ a) : of a ∈ D := (mem _).mpr (hg a ha)
  have aux (n : ℕ) (c : C₂ Y) (hc : (end₂ ^ n) c ∈ D) :
      f c = descend f g n (boundary2 c) := by
    induction n generalizing c with
    | zero =>
      rw [pow_zero,AddMonoid.End.one_apply] at hc
      exact (mem _).mp hc
    | succ n ih =>
      rw [pow_succ] at hc
      have step := ih (d₂ c) hc
      rw [chain₂] at step
      have corr := hf (h₂ c)
      rw [hom₂,map_sub,map_sub,step] at corr
      rw [descend,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
      calc
        _ = f c + 0 := (add_zero _).symm
        _ = _ := by rw [← corr]; abel
  refine ⟨descend f g,fun c => ?_⟩
  filter_upwards [small b hδ D onTiny c] with n hn
  exact aux n c hn

theorem integers {p : C(Y,X)} {S : Set (Tri X)} (h : Straightens p S)
    (c : C₂ Y) (hc : boundary2 c = 0) :
    ∃ y, c - boundary3 y ∈ AddSubgroup.closure (of '' {u : Tri Y | p.comp u ∈ S}) := by
  let B := AddSubgroup.closure (of '' {u : Tri Y | p.comp u ∈ S})
  let D := B ⊔ (boundary3 (X := Y)).range
  let f := QuotientAddGroup.mk' D
  have mem (a : C₂ Y) : f a = 0 ↔ a ∈ D := QuotientAddGroup.eq_zero_iff _
  obtain ⟨G,hG⟩ := eventually_primitive h f
    (fun y => (mem _).mpr ((le_sup_right : (boundary3 (X := Y)).range ≤ D) ⟨y,rfl⟩))
    (fun a ha => (mem _).mpr (show of a ∈ D from
      (le_sup_left : B ≤ D) (AddSubgroup.subset_closure ⟨a,ha,rfl⟩)))
  obtain ⟨n,hn⟩ := (hG c).exists
  rw [hc,map_zero] at hn
  obtain ⟨w,hw,_,⟨y,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp ((mem c).mp hn)
  exact ⟨y,by rw [← he,add_sub_cancel_right]; exact hw⟩


theorem fields {p : C(Y,X)} {S : Set (Tri X)} (h : Straightens p S)
    (F : Type) [Field F] (c : Chains F (RudolphCochainCover.Rel (∅ : Set Y) Δ2))
    (hc : rel2 F ∅ c = 0) :
    ∃ y, c - rel3 F ∅ y ∈ Submodule.span F (gen F ∅ '' {u : Tri Y | p.comp u ∈ S}) := by
  let B := Submodule.span F (gen F ∅ '' {u : Tri Y | p.comp u ∈ S})
  let D := B ⊔ LinearMap.range (rel3 F ∅)
  have mem : c ∈ D := by
    by_contra no
    obtain ⟨f,hf,hD⟩ := Submodule.exists_le_ker_of_notMem no
    have kill (w) : f (rel3 F ∅ w) = 0 :=
      hD (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
    have k : (RudolphFieldShift.restrict f).comp boundary3 = 0 := by
      apply lift_ext
      intro u
      have e := kill (gen F ∅ u)
      rw [face₃,map_sub,map_add,map_sub] at e
      simpa only [RudolphFieldShift.restrict,boundary3,AddMonoidHom.comp_apply,lift_apply_of,
        map_sub,map_add,AddMonoidHom.zero_apply] using e
    have hs (a : Tri Y) (ha : p.comp a ∈ S) : RudolphFieldShift.restrict f (of a) = 0 := by
      rw [RudolphFieldShift.restrict,lift_apply_of]
      exact hD (Submodule.mem_sup_left (Submodule.subset_span ⟨a,ha,rfl⟩))
    obtain ⟨G,hG⟩ := eventually_primitive h (RudolphFieldShift.restrict f) (DFunLike.congr_fun k) hs
    have every (v : Chains F (Basis Y Δ2)) :
        ∀ᶠ n in atTop, f v = RudolphFieldShift.extend F (G n) (rel2 F ∅ v) := by
      induction v using Finsupp.induction_linear with
      | zero => exact Eventually.of_forall fun n => by rw [map_zero,map_zero,map_zero]
      | add a b ha hb =>
        filter_upwards [ha,hb] with n hn hm
        rw [map_add,map_add,map_add,hn,hm]
      | single a x =>
        filter_upwards [hG (of a.val)] with n hn
        have eq : Finsupp.single a x = x • gen F ∅ a.val := by
          rw [gen,dite_eq_right a.property,Finsupp.smul_single,smul_eq_mul,mul_one]
        rw [eq,map_smul,map_smul,map_smul,face₂,map_sub,map_add,extend_gen 0,extend_gen 0,extend_gen 0]
        simp only [RudolphFieldShift.restrict,boundary2,lift_apply_of,map_sub,map_add] at hn
        rw [hn]
    obtain ⟨n,hn⟩ := (every c).exists
    exact hf (by rw [hn,hc,map_zero])
  obtain ⟨w,hw,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  exact ⟨y,by rw [← he,add_sub_cancel_right]; exact hw⟩

theorem represent : Represent_Stmt := by
  intro k d hd h
  obtain ⟨S,hS,all⟩ := straighten hd h
  exact ⟨S,hS,fun Y _ p hp => ⟨integers (all Y p hp),fields (all Y p hp)⟩⟩

end
end Frontier.RudolphRepresent
