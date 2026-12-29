module

public import Frontier.RudolphSplice5Symmetry.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Spin
namespace Frontier.RudolphSplice5Symmetry

theorem initial_action : Acts initial (1/4) starPair := by
  let f : ↥sphere3 → ↥sphere3 := fun x => ⟨(conj x.val.1,conj x.val.2), by
    simpa [sphere3,radiusSq] using x.property⟩
  have c : Continuous f := by unfold f; fun_prop
  have i : Function.Involutive f := fun x => Subtype.ext (by simp [f])
  refine ⟨⟨⟨f,f,i,i⟩,c,c⟩,?_⟩
  intro x y _ e
  change (conj x.val.1,conj x.val.2) = _
  rw [e]
  simp only [initial,RudolphLongitude.chart,starPair,Circle.coe_inv_eq_conj,real_smul,map_mul,conj_ofReal,normSq_conj]

theorem restrict_action {T : Chart} (h : Tube T (1/4)) (act : Acts T (1/4) starPair) :
    Reversible T := by
  obtain ⟨g,hg⟩ := act
  let inside : ↥(outside T (1/4)) → ↥sphere3 := fun x => ⟨_,x.property.1⟩
  have mem (z : ↥sphere3) : z.val ∈ outside T (1/4) ↔ (g z).val ∈ outside T (1/4) := by
    constructor
    · intro m
      refine ⟨(g z).property,?_⟩
      rintro ⟨y,hy,e⟩
      change ‖y.2‖ < 1/4 at hy
      have s : ‖(starPair y).2‖ < 1/4 := by simpa [starPair] using hy
      let v : ↥sphere3 := ⟨_,h.round (show starPair y ∈ solid (1/4) from s.le)⟩
      have ez := hg v _ s.le rfl
      rw [show starPair (starPair y) = y by simp [starPair],e] at ez
      exact m.2 ⟨_,s,congrArg Subtype.val (g.injective (Subtype.ext ez : g v = g z))⟩
    intro m
    refine ⟨z.property,?_⟩
    rintro ⟨y,hy,e⟩
    change ‖y.2‖ < 1/4 at hy
    exact m.2 ⟨starPair y,show ‖(starPair y).2‖ < 1/4 by simpa [starPair] using hy,
      (hg z _ hy.le e.symm).symm⟩
  let f (x : ↥(outside T (1/4))) : ↥(outside T (1/4)) :=
    ⟨_,(mem (inside x)).mp x.property⟩
  have ci : Continuous inside := continuous_subtype_val.subtype_mk _
  have cf : Continuous f := (continuous_subtype_val.comp (g.continuous.comp ci)).subtype_mk _
  have inj : Function.Injective f := fun x y e => Subtype.ext (congrArg (fun x : ↥sphere3 => x.val)
    (g.injective (Subtype.ext (congrArg (fun x : ↥(outside T (1/4)) => x.val) e) : g (inside x) = g (inside y))))
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨z,e⟩ := g.surjective (inside x)
    refine ⟨⟨z.val,(mem z).mpr (by rw [e]; exact x.property)⟩,Subtype.ext (congrArg (fun x : ↥sphere3 => x.val) e)⟩
  let _ := isCompact_iff_compactSpace.mp h.compact
  have c : Continuous (Equiv.ofBijective f ⟨inj,sur⟩) := cf
  refine ⟨c.homeoOfEquivCompactToT2,?_⟩
  intro x z w
  let q : Point := (z,(1/4:ℂ)*w)
  have nq : ‖q.2‖ = 1/4 := by simp only [q,norm_mul,Circle.norm_coe]; norm_num
  let a : ↥(outside T (1/4)) := ⟨_,(rim h nq.le).mpr nq⟩
  have eq : (f a).val = face T z⁻¹ w⁻¹ := by
    refine (hg (inside a) q nq.le rfl).trans (congrArg T ?_)
    simp only [q,starPair,Circle.coe_inv_eq_conj,map_mul,map_div₀,map_one,map_ofNat]
  change x.val = a.val ↔ (f x).val = face T z⁻¹ w⁻¹
  rw [← eq]
  exact ⟨fun e => congrArg (fun v => (f v).val) (Subtype.ext e),
    fun e => congrArg Subtype.val (inj (Subtype.ext e))⟩

private theorem prep {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}
    (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) → Acts T (1/4) starPair →
        Acts (nest a ρ j d ts T) (1/4) starPair := by
  induction ts generalizing xs e l b j d with
  | nil => exact Eventually.of_forall fun _ _ _ h => h
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have rest := ih more le_rfl (gain_ne st)
    have pos := Nat.sub_pos_of_lt (lt.trans_lt st.increasing)
    have tiny : ∀ᶠ (ρ : ℝ) in 𝓝 (0:ℝ), 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖ < 1/4 := by
      have cont : Continuous (fun ρ : ℝ => 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖) := by fun_prop
      have z : 4 * ‖ratio a d t * ((0:ℝ):ℂ)^(t.β-j)‖ < 1/4 := by
        rw [ofReal_zero,zero_pow pos.ne',mul_zero,norm_zero,mul_zero]
        norm_num
      exact (cont.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds z)
    filter_upwards [rest,tiny.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),self_mem_nhdsWithin]
      with ρ next hrho hρ
    intro T ready act
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    have resizedT := resized T _ ready _ nz hrho.le
    exact next _ (satellite _ resizedT _ _ hp (hp.trans st.positive.2) st.primitive).1
      (cable_star resizedT.1 (resize_star ready act _ nz hrho.le) _ _ hp)

theorem model_reversal : Model_Stmt := by
  intro m a ts ht
  filter_upwards [prep ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0),
    (RudolphBookNest.nested m a ts ht).2] with ρ step ready
  exact restrict_action ready.1 (step _ (RudolphBookBasis.base.2 _ (by norm_num)
    (by norm_num)).2.1 initial_action)

theorem transfer {T U : Chart} {s : Bool} (rev : Reversible T)
    {h} (mv : Transports T U (1/4) s h) : Reversible U := by
  obtain ⟨f,hf⟩ := rev
  let a (z : Circle) := if s then z else z⁻¹
  have face_mv (x : ↥(outside T (1/4))) (z w : Circle) :
      x.val = face T (a z) w ↔ (h x).val = face U z w := by
    have e : ‖(1/4:ℂ)*w‖ = 1/4 := by simp only [norm_mul,Circle.norm_coe]; norm_num
    have mv' := mv.1 x (a z,(1/4:ℂ)*w) e
    rw [show RudolphSignedBook.flip s (a z,(1/4:ℂ)*w) = (z,(1/4:ℂ)*w) by cases s <;> simp [RudolphSignedBook.flip,a]] at mv'
    exact mv'
  refine ⟨(h.symm.trans f).trans h,?_⟩
  intro x z w
  obtain ⟨y,rfl⟩ := h.surjective x
  change (h y).val = _ ↔ (h (f (h.symm (h y)))).val = _
  rw [h.symm_apply_apply,← face_mv,← face_mv,hf]
  rw [show a z⁻¹ = (a z)⁻¹ by cases s <;> simp [a]]

theorem occurrences : Occurrences_Stmt := by
  intro n m K idx pos G
  filter_upwards [eventually_all.mpr (fun i => model_reversal _ _ _ (G.rep i).tower)] with ρ h
  intro W A hw j
  obtain ⟨g,mv⟩ := (hw.1.2 j).2
  exact transfer (h (idx j)) mv

end Frontier.RudolphSplice5Symmetry
end
