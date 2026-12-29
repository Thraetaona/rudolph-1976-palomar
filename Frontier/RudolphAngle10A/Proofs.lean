module

public import Frontier.RudolphAngle10A.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphAngle10A

/-- A strict nondegenerate germ extends in real dimension two. -/
theorem extend {f : ℂ → ℂ} {a : ℂ} (hf : HasStrictDerivAt f a 1) (ha : a ≠ 0) :
    ∃ g : ℂ ≃ₜ ℂ, ∀ᶠ z in 𝓝 (1:ℂ), g z = f z := by
  let L : ℂ ≃L[ℝ] ℂ :=
    ((ContinuousLinearEquiv.unitsEquivAut ℂ) (Units.mk0 a ha)).restrictScalars ℝ
  have deriv : HasStrictFDerivAt f (L : ℂ →L[ℝ] ℂ) 1 :=
    (hf.hasStrictFDerivAt_equiv ha).restrictScalars ℝ
  have pos : 0 < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊ :=
    L.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton ℂ)
  obtain ⟨c,hc,hc'⟩ := exists_pos_mul_lt (inv_pos.mpr pos) (lipschitzExtensionConstant ℂ)
  obtain ⟨s,hs,ap⟩ := deriv.approximates_deriv_on_nhds (.inr hc)
  obtain ⟨g,eq⟩ := ap.exists_homeomorph_extension (.inr hc')
  exact ⟨g,Filter.mem_of_superset hs (fun _ hz => (eq hz).symm)⟩

/-- Move a second point without disturbing even a whole neighborhood of one. -/
theorem adjust {x : ℂ} (hx : x ≠ 1) :
    ∃ k : ℂ ≃ₜ ℂ, k x = 0 ∧ ∀ᶠ z in 𝓝 (1:ℂ), k z = z := by
  let A (x : ℂ) (i : Fin 2) := if i = 0 then x else 1
  have inj (a : ℂ) (ha : a ≠ 1) : Function.Injective (A a) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A,ha,Ne.symm ha]
  obtain ⟨k,law⟩ := RudolphPlaced9.place (inj _ hx) (inj 0 zero_ne_one)
  have fix : k (x+0) = 0+0 := (law 0).self_of_nhds
  refine ⟨k,by simpa using fix,?_⟩
  have ct : Tendsto (fun z : ℂ => z-1) (𝓝 1) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z-1) by fun_prop).tendsto 1
  filter_upwards [ct.eventually (law 1)] with z h
  change k (1+(z-1)) = 1+(z-1) at h
  simpa only [add_sub_cancel] using h

theorem straight : Straight_Stmt := by
  intro m hm
  have pos : (m:ℂ) * (1:ℂ)^(m-1) ≠ 0 := by simp [hm.ne']
  obtain ⟨g,hg⟩ := extend (hasStrictDerivAt_pow m 1) pos
  have g1 : g 1 = 1 := hg.self_of_nhds.trans (one_pow _)
  have ne : g.symm 0 ≠ 1 := by
    intro bad
    exact zero_ne_one ((g.symm_apply_eq.mp bad).trans g1)
  obtain ⟨k,k0,localEq⟩ := adjust ne
  refine ⟨g.symm.trans k,k0,?_⟩
  filter_upwards [hg,localEq] with z hz hk
  rw [Homeomorph.trans_apply,← hz,g.symm_apply_apply,hk]

theorem spin : Spin_Stmt := by
  intro m hm
  obtain ⟨h,h0,near⟩ := straight hm
  let p (z : ℂ) := z^m
  have tp : Tendsto p (coclosedCompact ℂ) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
    exact tendsto_pow_cobounded_cobounded hm.ne'
  let P : C(R,R) := ⟨OnePoint.map p,OnePoint.continuous_map (by unfold p; fun_prop) tp⟩
  let H : R ≃ₜ R := h.onePointCongr
  let F : C(R,R) := ⟨H ∘ P,H.continuous.comp P.continuous⟩
  have val (w : ℂ) : F ↑w = ↑(h (w^m)) := rfl
  have f0 : F ↑(0:ℂ) = ↑(0:ℂ) := by rw [val,zero_pow hm.ne',h0]
  have pinf : F ∞ = ∞ := rfl
  have onto : Function.Surjective P := by
    intro t
    induction t using OnePoint.rec with
    | infty => exact ⟨∞,rfl⟩
    | coe z =>
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z hm
      exact ⟨↑x,congrArg OnePoint.some hx⟩
  have fib (t : R) : (P ⁻¹' {t}).Finite := by
    induction t using OnePoint.rec with
    | infty =>
      apply (finite_singleton (∞ : R)).subset
      intro z hz
      induction z using OnePoint.rec with
      | infty => exact rfl
      | coe x => exact False.elim (OnePoint.coe_ne_infty (x^m) hz)
    | coe y =>
      apply ((RudolphTiles8.fin hm y).image OnePoint.some).subset
      intro z hz
      induction z using OnePoint.rec with
      | infty => exact False.elim (OnePoint.coe_ne_infty y (Eq.symm hz))
      | coe x => exact ⟨x,OnePoint.coe_eq_coe.mp hz,rfl⟩
  have reg : IsCoveringMapOn F ordinary := by
    apply IsCoveringMapOn.of_isLocalHomeomorphOn F.continuous
    apply IsLocalHomeomorphOn.mk
    intro z hz
    change F z ∈ ordinary at hz
    induction z using OnePoint.rec with
    | infty => exact (hz.2.2 pinf).elim
    | coe x =>
      have nz : x^m ≠ 0 := by
        intro ex
        apply hz.1
        rw [val,ex,h0]
      obtain ⟨d,dx,hd⟩ :=
        (isCoveringMapOn_npow m (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)).isLocalHomeomorphOn x nz
      let i : OpenPartialHomeomorph ℂ R :=
        OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _
      have all (u) : u ∈ i.source := Set.mem_univ _
      have li (u : ℂ) : i.symm ↑u = u := i.left_inv (all u)
      let e := i.symm.trans (d.trans (h.toOpenPartialHomeomorph.trans i))
      refine ⟨e,⟨i.map_source (all x),?_⟩,?_⟩
      · change i.symm ↑x ∈ (d.trans (h.toOpenPartialHomeomorph.trans i)).source
        rw [li]
        exact ⟨dx,Set.mem_univ _,all _⟩
      intro w hw
      have im : w ∈ i.target := hw.1
      have eq : (↑(i.symm w) : R) = w := i.right_inv im
      change F w = ↑(h (d (i.symm w)))
      rw [← hd]
      exact (congrArg F eq).symm
  let a := Complex.exp (2*Real.pi*Complex.I/m)
  have prim : IsPrimitiveRoot a m := Complex.isPrimitiveRoot_exp m hm.ne'
  let y (j : Fin m) := a ^ j.val
  refine ⟨F,y,⟨H.surjective.comp onto,?_,reg,fun _ => rfl⟩,f0,pinf,?_,?_⟩
  · intro t
    apply (fib (H.symm t)).subset
    intro z hz
    exact H.eq_symm_apply.mpr hz
  · exact fun i j e => Fin.ext (prim.pow_inj i.isLt j.isLt e)
  intro j
  have root : y j ^ m = 1 := by
    unfold y
    rw [← pow_mul,mul_comm,pow_mul,prim.pow_eq_one,one_pow]
  have yn : y j ≠ 0 := by
    intro bad
    rw [bad,zero_pow hm.ne'] at root
    exact zero_ne_one root
  refine ⟨root,?_⟩
  have ct : Tendsto (fun z => z / y j) (𝓝 (y j)) (𝓝 1) := by
    simpa only [div_self yn] using (show Continuous (fun z => z / y j) by fun_prop).tendsto (y j)
  filter_upwards [ct.eventually near] with z hz
  change h ((z/y j)^m) = z/y j at hz
  rw [div_pow,root,div_one] at hz
  rw [val,hz]

open Frontier.RudolphConnector9 (CoreD closed unit)
open Frontier.RudolphSmooth (disk2)

/-- Glue the closed coordinate formulas using the actual parametrized boundary.
Unique representatives give the bijection without any inverse-continuity
claim about a disjoint sum of representatives. -/
theorem globe {Y : Type} [TopologicalSpace Y] {S : Set Y} [CompactSpace ↥S]
    {m : ℕ} {l : Fin m → C(Circle,Y)} {γ : Fin m → C(Circle,↥S)}
    (G : Globe S l) (rim : ∀ j z, (γ j z).val = l j z)
    {y : Fin m → ℂ} (inj : Function.Injective y) :
    ∃ H : Space γ ≃ₜ R, ∀ j, ∃ b : ℂ, b ≠ 0 ∧
      ∀ᶠ z : Core in 𝓝 zero, H (disk γ j z) = ↑(y j + b*z.val) := by
  obtain ⟨A,D,bij,bnd,_,law⟩ := G y inj
  let v : Space γ ≃ (↥S ⊕ (Fin m × CoreD)) := ⟨Space.val,Space.mk,fun _ => rfl,fun _ => rfl⟩
  let H : Space γ ≃ R := v.trans (Equiv.ofBijective _ bij)
  have patch (j : Fin m) : H ∘ fill γ j = D j := by
    funext z
    unfold Function.comp
    by_cases inD : ‖z.val‖ < 1
    · change H (fill γ j (includeCore ⟨z.val,inD⟩)) = _
      rw [fillCore]
      rfl
    let u := polar z inD
    obtain ⟨x,hx,a⟩ := bnd j u
    have e : γ j u = x := Subtype.ext ((rim j u).trans hx.symm)
    change H (fill γ j (edge u)) = D j (unit u)
    rw [fillEdge,e]
    exact a
  have ct : Continuous H := by
    refine (quotient γ).continuous_iff.mpr
      (continuous_sum_dom.mpr ⟨A.continuous,continuous_sigma_iff.mpr ?_⟩)
    intro j
    change Continuous (H ∘ fill γ j)
    rw [patch]
    exact (D j).continuous
  let _ := (glued γ).2.2.2
  exact ⟨ct.homeoOfEquivCompactToT2,law⟩

theorem cap : Cap_Stmt := by
  intro Y _ S _ m l γ hm G rim
  obtain ⟨F,y,cover,_,_,inj,rot⟩ := spin hm
  obtain ⟨H,law⟩ := globe G rim inj
  let f : C(Space γ,R) := ⟨F ∘ H,F.continuous.comp H.continuous⟩
  refine ⟨f,⟨cover.1.comp H.surjective,?_,?_,fun _ => rfl⟩,?_⟩
  · intro z
    change (H ⁻¹' (F ⁻¹' {z})).Finite
    exact (cover.2.1 z).preimage H.injective.injOn
  · let _ := (glued γ).2.2.2
    let _ : T2Space (Space γ) := H.isEmbedding.t2Space
    apply IsCoveringMapOn.of_isLocalHomeomorphOn f.continuous
    intro x hx
    obtain ⟨e,he,eq⟩ := cover.2.2.1.isLocalHomeomorphOn (H x) hx
    refine ⟨H.toOpenPartialHomeomorph.trans e,⟨Set.mem_univ _,he⟩,?_⟩
    funext z
    exact congrFun eq (H z)
  intro j
  obtain ⟨b,hb,aff⟩ := law j
  obtain ⟨root,localRot⟩ := rot j
  have ne : y j ≠ 0 := by
    intro bad
    rw [bad,zero_pow hm.ne'] at root
    exact zero_ne_one root
  have ct : Tendsto (fun z : Core => y j + b*z.val) (𝓝 zero) (𝓝 (y j)) := by
    simpa [zero] using (show Continuous (fun z : Core => y j + b*z.val) by fun_prop).tendsto zero
  have near : ∀ᶠ z : Core in 𝓝 zero, f (disk γ j z) = ↑(1 + (b/y j)*z.val) := by
    filter_upwards [aff,ct.eventually localRot] with z hz hz'
    change F (H (disk γ j z)) = _
    rw [hz,hz',add_div,div_self ne,div_mul_eq_mul_div]
  have center : f (disk γ j zero) = ↑(1:ℂ) := by
    simpa [zero] using near.self_of_nhds
  obtain ⟨ε,hε,small⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨center,1,b/y j,ε,by decide,div_ne_zero hb ne,hε,?_⟩
  intro z _ hz
  rw [pow_one]
  exact small (show dist z zero < ε from by
    change dist z.val (0 : ℂ) < ε
    rwa [dist_zero_right])

end Frontier.RudolphAngle10A
end
