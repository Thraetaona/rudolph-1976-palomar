module

public import Frontier.RudolphClassical7Join.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port
namespace Frontier.RudolphClassical7Join

theorem near_map {H w U b} (h : Run H) (P : Port H (tube H w) U)
    (k : Knot b) (n : Near b U) :
    SmoothNear (J ×ˢ circle1) (graft H w b) := by
  let f := fun p : ℝ × ℂ => (p.1,b p.2)
  let S := {p | ContDiffAt ℝ ∞ (graft H w b) p}
  refine ⟨interior S,isOpen_interior,?_,fun _ q =>
    (show ContDiffAt ℝ ∞ (graft H w b) _ from interior_subset q).contDiffWithinAt⟩
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have D : ∀ᶠ p in 𝓝 (t,z), ContDiffAt ℝ ∞ f p := by
    obtain ⟨_,op,sub,sm⟩ := k.smooth
    filter_upwards [continuousAt_snd.eventually (op.mem_nhds (sub hz))] with p hp
    exact contDiffAt_fst.prodMk ((sm.contDiffAt (op.mem_nhds hp)).comp p contDiffAt_snd)
  have g : ∀ᶠ q in 𝓝 (f (t,z)), ContDiffAt ℝ ∞ (tube H w) q := by
    rcases n _ hz with u|v
    · exact ((P.1 t ht).2 _ u.1).1
    change ∀ᶠ q in 𝓝 (t,b z), ContDiffAt ℝ ∞ (tube H w) q
    rw [v.self_of_nhds hz]
    exact (tubular h w t ht z hz).2.1
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [D,D.self_of_nhds.continuousAt.eventually g] with p d q
  exact q.comp p d

theorem insert_run : Graft_Stmt := by
  intro H w U b h P k n
  have sm := near_map h P k n
  refine ⟨sm,?_⟩
  intro t ht
  let g := fiber (graft H w b) t
  have near : SmoothNear circle1 g := by
    obtain ⟨V,op,sub,d⟩ := sm
    let f := fun z : ℂ => (t,z)
    have s : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
    exact ⟨f ⁻¹' V,op.preimage s.continuous,fun _ hz => sub ⟨ht,hz⟩,
      d.comp s.contDiffOn (fun _ h => h)⟩
  have idle (z) (hz : z ∈ circle1) (q : b z = standard z) : g z = H (t,z) :=
    (congrArg (fun x => tube H w (t,x)) q).trans (central H w t hz)
  have idle' (z) (hz : z ∈ circle1) (q : ∀ᶠ y in 𝓝 z, y ∈ circle1 → b y = standard y) :
      g z = H (t,z) := idle z hz (q.self_of_nhds hz)
  refine ⟨near,?_,?_,?_⟩
  · intro z hz
    rcases n _ hz with u|e
    · exact ((P.1 t ht).2 _ u.1).2.2 (k.round hz)
    change g z ∈ sphere3
    rw [idle' _ hz e]
    exact (h.2 t ht).round hz
  · intro z hz y hy eq
    change g z = g y at eq
    rcases n _ hz with u|e <;> rcases n _ hy with v|d
    · exact k.injective hz hy ((P.1 t ht).1 u.1 v.1 eq)
    · exact k.injective hz hy ((P.2 t ht _ u.1 _ hy (eq.trans (idle' _ hy d))).trans
        (d.self_of_nhds hy).symm)
    · exact k.injective hz hy ((e.self_of_nhds hz).trans
        (P.2 t ht _ v.1 _ hz (eq.symm.trans (idle' _ hz e))).symm)
    · exact (h.2 t ht).injective hz hy ((idle' _ hz e).symm.trans (eq.trans (idle' _ hy d)))
  intro z hz
  rcases n _ hz with u|e
  · obtain ⟨s,i,_⟩ := (P.1 t ht).2 _ u.1
    have df : DifferentiableAt ℝ (fun x => tube H w (t,x)) (b z) :=
      (s.self_of_nhds.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have db := (ksmooth k hz).differentiableAt (by simp)
    change tangent ((fun x => tube H w (t,x)) ∘ b) z ≠ 0
    rw [tangent,fderiv_comp z df db,ContinuousLinearMap.comp_apply]
    exact (map_ne_zero_iff _ i).mpr (k.regular _ hz)
  obtain ⟨_,op,sub,d⟩ := near
  change tangent g z ≠ 0
  rw [same_tangent g (fiber H t) z hz ((d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt
    (by simp)) ((ksmooth (h.2 t ht) hz).differentiableAt (by simp))
    (e.mono fun y r hy => idle y hy (r hy))]
  exact (h.2 t ht).regular _ hz

theorem carry : Carry_Stmt := by
  intro a a' ka iso e₀ e₁
  obtain ⟨H,sm,k,p,q⟩ := (Frontier.RudolphAmbient.compare _ _ ka).2.mp iso
  have h : Run H := ⟨sm,k⟩
  have s : -I ∈ circle1 := by simp [circle1]
  obtain ⟨w,g⟩ := slope h _ s
  obtain ⟨V,op,v,P⟩ := port h _ s g
  have j₀ : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have j₁ : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have nw := (g 0 j₀).1
  let L := fun t (u : Loop) (x : E) =>
    (x ∈ sphere3 → tube H w (t,x) = x) ∧ (x.1 ∈ circle1 → u x.1 = standard x.1)
  have l {t} (ht : t ∈ J) {u} (b : ∀ z ∈ circle1, H (t,z) = u z)
      (e : ∀ᶠ y in 𝓝 (-I), y ∈ circle1 → u y = standard y) :
      ∀ᶠ x in 𝓝 (standard (-I)), L t u x :=
    (Frontier.RudolphClassical7Track.idle h nw t ht _ s
      (e.mono fun y ey hy => (b y hy).trans (ey hy))).and (by
        have c : Tendsto (Prod.fst : E → ℂ) (𝓝 (standard (-I))) (𝓝 (-I)) := continuousAt_fst
        exact c.eventually e)
  let U := V ∩ {x | L 0 a x ∧ L 1 a' x}
  refine ⟨U,inter_mem (op.mem_nhds v) ((l j₀ p e₀).and (l j₁ q e₁)),?_⟩
  intro b kb near
  have nb : Near b V := by
    intro z hz
    exact (near z hz).imp_left fun e => ⟨e.1.1,e.2.1⟩
  obtain ⟨c,d⟩ := insert_run h P kb nb
  have ends {t u} (f : ∀ z ∈ circle1, H (t,z) = u z) (m : ∀ x ∈ U, L t u x)
      (z) (hz : z ∈ circle1) : graft H w b (t,z) = u z + b z - standard z := by
    unfold graft
    rcases near z hz with y|y
    · have e : u z = standard z := (m _ y.2).2 hz
      rw [(m _ y.1).1 (kb.round hz),e,add_sub_cancel_left]
    rw [y.self_of_nhds hz,central H w t hz,f z hz,add_sub_cancel_right]
  exact ⟨_,c,d,ends p (fun _ j => j.2.1),ends q (fun _ j => j.2.2)⟩

end Frontier.RudolphClassical7Join
end

