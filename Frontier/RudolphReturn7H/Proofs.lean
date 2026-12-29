module

public import Frontier.RudolphReturn7H.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7H
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphReturn7F
open Frontier.RudolphCaps5Band Frontier.RudolphBookScale Frontier.RudolphReturn7B

private theorem old {T U r a n} {A : Book ↥(outside T r)} {D : Book ↥(outside U a)}
    (h : Tube T r) (k : IncAt A D n) (hn : 0 < n) (sa : Rotational A (faceSet T r))
    (le : U '' solid a ⊆ T '' solid r) :
    Across D (faceSet U a) {x | x.val ∈ outside T r} := by
  let _ := isCompact_iff_compactSpace.mp h.compact
  obtain ⟨j,inc,ej⟩ := k
  have eq : {x : ↥(outside U a) | x.val ∈ outside T r} = range j := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x.val,hx⟩,Subtype.ext (ej _)⟩
    rintro ⟨y,rfl⟩
    change (j y).val ∈ outside T r
    rw [ej]
    exact y.property
  rw [eq]
  apply RudolphReturn7F.patch inc hn sa
  intro x av
  change x.val ∉ T '' solid r at av
  have avoid : (j x).val ∉ T '' solid r := by rwa [ej]
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,fun m => avoid (le m)⟩
  have op := ((solid_compact _).image_of_continuousOn h.cont).isClosed.isOpen_compl
  have c := op.preimage (continuous_subtype_val (p := fun z => z ∈ outside U a))
  filter_upwards [c.mem_nhds (x := j x) avoid] with y hy
  have ok : y.val ∈ outside T r := by
    refine ⟨y.property.1,?_⟩
    rintro ⟨u,hu,eu⟩
    exact hy ⟨u,(show ‖u.2‖ < r from hu).le,eu⟩
  exact ⟨⟨_,ok⟩,Subtype.ext (ej _)⟩

private theorem shorter {T r} (h : Ready T r) {a : ℝ} (ha : 0 < a) (le : a ≤ r)
    {p q : ℕ} (hq : 0 < q) {A} (hA : Marked T r (p/q:ℝ) A) (sep : Rotational A (faceSet T r)) :
    ∃ D, Marked T a (p/q:ℝ) D ∧ IncAt A D 1 ∧
      (∀ x, x.val ∉ outside T r → Turns D q x) ∧ Rotational D (faceSet T a) := by
  obtain ⟨C,hc,mc⟩ := band_book (r := r) ha (p/q:ℝ)
  have cb : IsCompact (band a r) := (solid_compact r).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have cov := shrink_cover h.1 le
  obtain ⟨_,D,ld,rd⟩ := merge (U := band a r) h.1 inter_subset_left cb cov A A C hA (identity A)
    (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
  have inc := incAt (identity A) ld
    (fun x => (Set.ext_iff.mp cov _).mpr (Or.inl x.property))
  have sa : Rotational D (faceSet T a) := by
    have o := old h.1 inc (by decide) sep (image_mono (show solid a ⊆ solid r from
      fun _ hx => le_trans hx le))
    let S := {x : ↥(outside T a) | x.val ∈ T '' band a r}
    refine RudolphReturn7F.combine o (R := S) ?_ (fun x => (Set.ext_iff.mp cov _).mp x.property)
    intro u t _ x _ fix
    left
    by_cases hx : x ∈ S
    · obtain ⟨y,hy,ey⟩ := hx
      let v : ↥(band a r) := ⟨y,hy⟩
      have ex : T (roll (p/q:ℝ) t y) = T y := by
        have e := (rd v x ey.symm).2 t
        rw [show D.flow.go (t,x) = x from fix] at e
        change x.val = T (C.flow.go (t,v)).val at e
        rw [mc] at e
        exact e.symm.trans ey.symm
      have ok : roll (p/q:ℝ) t y ∈ solid r := by
        change ‖(roll _ _ _).2‖ ≤ r
        rw [roll_norm]
        exact hy.1
      have same := h.1.inj ok hy.1 ex
      have a₁ : cis (t * (p/q:ℝ)) = 1 :=
        mul_right_cancel ((congrArg Prod.fst same).trans (one_mul _).symm)
      have a₂ := RudolphReturn7B.advance_one fix
      filter_upwards with z hz _
      obtain ⟨w,hw,ew⟩ := hz
      apply Subtype.ext
      rw [(rd ⟨w,hw⟩ z ew.symm).2]
      change T (C.flow.go (t,⟨w,hw⟩)).val = z.val
      rw [mc,roll,a₁,a₂,Circle.coe_one,one_mul,one_mul]
      exact ew
    have closed : IsClosed S :=
      (cb.image_of_continuousOn (h.1.cont.mono inter_subset_left)).isClosed.preimage continuous_subtype_val
    filter_upwards [closed.isOpen_compl.mem_nhds hx] with y hy mem
    exact (hy mem).elim
  refine ⟨D,?_,inc,?_,sa⟩
  · intro x y hy he
    let u : ↥(band a r) := ⟨y,hy.le.trans le,hy.ge⟩
    obtain ⟨l,n⟩ := rd u x he
    exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩
  intro x ex
  obtain ⟨y,hy,ey⟩ := ((Set.ext_iff.mp cov _).mp x.property).resolve_left ex
  let u : ↥(band a r) := ⟨y,hy⟩
  have nq : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have k : (q:ℝ)*(p/q:ℝ) = p := mul_div_cancel₀ _ nq
  apply Subtype.ext
  rw [(rd u x ey.symm).2]
  change T (C.flow.go (_,u)).val = x.val
  rw [mc,RudolphPatternChart.roll,k,integral,integral,one_mul,Circle.coe_one,one_mul]
  exact ey

theorem extend : Widen_Stmt := by
  intro T r h s ns le p q hq A ma sep
  have hp := mul_pos (by norm_num : (0:ℝ) < 4) (norm_pos_iff.mpr ns)
  obtain ⟨B,mb,e,periodic,sb⟩ := shorter h hp le hq ma sep
  obtain ⟨D,md,d⟩ := reframeHere (shrink h hp le) (U := resize T s) (a := 4)
    ns rfl (fun _ => rfl) mb
  have inside (x : ↥(outside (resize T s) 4)) : x.val ∈ outside T (4 * ‖s‖) := by
    refine ⟨x.property.1,?_⟩
    rintro ⟨y,hy,ey⟩
    refine x.property.2 ⟨(y.1,y.2/s),?_,?_⟩
    · change ‖y.2/s‖ < 4
      rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr ns)]
      exact hy
    simpa [resize,mul_div_cancel₀ _ ns] using ey
  have sub : resize T s '' solid 4 ⊆ T '' solid (4 * ‖s‖) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(u.1,s*u.2),?_,rfl⟩
    change ‖s*u.2‖ ≤ 4 * ‖s‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have o := old (shrink h hp le).1 d (by decide) sb sub
  refine ⟨D,md,by simpa using composeAt e d,?_,RudolphReturn7F.combine o o (fun x => Or.inl (inside x))⟩
  intro x ex
  obtain ⟨j,inc,ej⟩ := d
  have h := delay inc (by decide) (by rw [one_mul] : 1*q ∣ q)
    ⟨x.val,inside x⟩ (periodic _ ex)
  rwa [show j ⟨_,inside x⟩ = x from Subtype.ext (ej _)] at h

theorem insert : Insert_Stmt := by
  intro T h p q hp hq cop A ma sep b
  obtain ⟨D,md,k,C,e,pat,site,he,clear⟩ := insertHere h hp hq cop ma b
  have sub : cable T p q '' solid (1/4) ⊆ T '' solid 4 := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,in_tube hp q (x := u) (le_trans hu (by norm_num : (1:ℝ)/4 ≤ 1/2)),rfl⟩
  have o := old h.1 k hp sep sub
  refine ⟨D,md,k,?_,C,e,pat,site,he,clear⟩
  let _ := isCompact_iff_compactSpace.mp (flow p q hp hq cop).1
  obtain ⟨ij,c,ph,go,_⟩ := site
  have inc : Inc C D 1 e := ⟨ij,c,ph,go⟩
  have r := RudolphReturn7F.patch inc (W := faceSet _ _) (by decide) (RudolphReturn7G.axis hp hq cop pat)
    (fun x hx => clear x (not_not.mp hx))
  apply RudolphReturn7F.combine o r
  intro x
  obtain a|⟨u,hu,eu⟩ := (Set.ext_iff.mp (shell_cover h.1 hp cop) _).mp x.property
  · exact Or.inl a
  exact Or.inr ⟨⟨_,hu⟩,Subtype.ext ((he _).trans eu)⟩

end Frontier.RudolphReturn7H
end
