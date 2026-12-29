module

public import Frontier.RudolphMeridian.Statements
public import Frontier.RudolphMayer.Proofs
public import Frontier.RudolphProduct.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMeridian
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphCircle
  Frontier.RudolphSingular Frontier.RudolphSmoothBoundary Set
open scoped unitInterval ComplexConjugate
noncomputable section

def zeroBall : ball4 := ⟨(0,0),by simp [ball4,radiusSq]⟩
def expandBall : (ContinuousMap.const ball4 zeroBall).Homotopy (ContinuousMap.id ball4) where
  toFun z := ⟨((z.1.val:ℂ)*z.2.val.1,(z.1.val:ℂ)*z.2.val.2),by
    have h : radiusSq z.2.val ≤ 1 := z.2.property
    change Complex.normSq _ + Complex.normSq _ ≤ 1
    rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,← mul_add]
    have h₁ := mul_nonneg z.1.2.1 z.1.2.1
    exact (mul_le_of_le_one_right h₁ h).trans ((mul_le_of_le_one_left z.1.2.1 z.1.2.2).trans z.1.2.2)⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; apply Subtype.ext; simp [zeroBall]
  map_one_left := by intro x; apply Subtype.ext; simp

def outside (d : Loop) : Set ball4 := {x | x.val ∉ d '' disk2}
def patch (e : OpenPartialHomeomorph E E) (r : ℝ) : Set ball4 :=
  {x | x.val ∈ e.target ∧ ‖(e.symm x.val).2‖ < r}
abbrev puncture (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) :=
  outside d ∩ patch e r

def toRaw (d : Loop) : C(↥(outside d), ↥(complement d)) :=
  ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,by fun_prop⟩
def toBall (d : Loop) : C(↥(complement d), ↥(outside d)) :=
  ⟨fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,by fun_prop⟩

variable {d : Loop} {e : OpenPartialHomeomorph E E} {r : ℝ} (T : Tube d e r)

theorem zOne : (1:ℂ) ∈ disk2 := by simp [disk2]
theorem zZero : (0:ℂ) ∈ disk2 := by simp [disk2]

include T
theorem source {z w : ℂ} (hz : z ∈ disk2) (hw : ‖w‖ < r) : (z,w) ∈ e.source :=
  T.band ⟨hz,by simpa only [Metric.mem_closedBall,dist_zero_right] using hw.le⟩

theorem openOutside : IsOpen (outside d) := by
  have hd : IsCompact disk2 := by
    simpa only [Metric.closedBall,dist_zero_right,disk2] using isCompact_closedBall (0:ℂ) 1
  have hc : ContinuousOn d disk2 := by
    have h : ContinuousOn (fun z : ℂ => e (z,0)) disk2 :=
      e.continuousOn.comp (by fun_prop) (fun _ hz => source T hz (by simpa using T.pos))
    exact h.congr (fun z hz => (T.zero z hz).symm)
  exact (hd.image_of_continuousOn hc).isClosed.isOpen_compl.preimage continuous_subtype_val

omit T in
theorem openPatch (e : OpenPartialHomeomorph E E) (r : ℝ) : IsOpen (patch e r) := by
  have h : IsOpen {x : E | ‖x.2‖ < r} := isOpen_lt continuous_snd.norm continuous_const
  exact (e.symm.isOpen_inter_preimage h).preimage continuous_subtype_val

theorem cover : outside d ∪ patch e r = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x.val ∈ d '' disk2
  · obtain ⟨z,hz,he⟩ := h
    have hp := source T hz (show ‖(0:ℂ)‖ < r by simpa using T.pos)
    right
    change x.val ∈ e.target ∧ ‖(e.symm x.val).2‖ < r
    rw [← he,← T.zero z hz,e.left_inv hp]
    exact ⟨e.map_source hp,by simpa using T.pos⟩
  · exact Or.inl h

def point (z w : ℂ) (hz : z ∈ disk2) (hw : ‖w‖ < r) : ↥(patch e r) :=
  let hp := source T hz hw
  ⟨⟨e (z,w),(T.ball _ hp).mpr hz⟩,e.map_source hp,by
    change ‖(e.symm (e (z,w))).2‖ < r
    rw [e.left_inv hp]; exact hw⟩

def puncturedPoint (z w : ℂ) (hz : z ∈ disk2) (hw : ‖w‖ < r) (hn : w ≠ 0) :
    ↥(puncture d e r) :=
  ⟨(point T z w hz hw).val,
    fun h => hn ((T.section_iff _ (source T hz hw)).mp h).2,
    (point T z w hz hw).property⟩

omit T in
def localCoords (e : OpenPartialHomeomorph E E) (r : ℝ) : C(↥(patch e r),E) :=
  ⟨fun x => e.symm x.val.val,e.symm.continuousOn.comp_continuous
    (show Continuous (fun x : ↥(patch e r) => x.val.val) by fun_prop) (fun x => x.property.1)⟩

theorem baseDisk (x : ↥(patch e r)) : (localCoords e r x).1 ∈ disk2 :=
  (T.ball _ (e.map_target x.property.1)).mp (by rw [e.right_inv x.property.1]; exact x.val.property)

omit T in
theorem fiberBall (x : ↥(patch e r)) : ‖(localCoords e r x).2‖ < r := x.property.2

omit T in
def coords (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) :
    C(↥(puncture d e r), E) :=
  (localCoords e r).comp (RudolphMayer.right (outside d) (patch e r))

theorem baseDisk' (x : ↥(puncture d e r)) : (coords d e r x).1 ∈ disk2 :=
  baseDisk T ⟨x.val,x.property.2⟩

omit T in
theorem fiberBall' (x : ↥(puncture d e r)) : ‖(coords d e r x).2‖ < r := x.property.2.2

theorem fiberNZ (x : ↥(puncture d e r)) : (coords d e r x).2 ≠ 0 := by
  intro h
  have bad := (T.section_iff _ (e.map_target x.property.2.1)).mpr ⟨baseDisk' T x,h⟩
  rw [e.right_inv x.property.2.1] at bad
  exact x.property.1 bad

omit T in
theorem scaleNorm (t : I) (w : ℂ) : ‖(t.val : ℂ)*w‖ = t.val * ‖w‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]

omit T in
theorem scaleBound (t : I) (w : ℂ) : ‖(t.val : ℂ)*w‖ ≤ ‖w‖ := by
  rw [scaleNorm]; exact mul_le_of_le_one_left (norm_nonneg w) t.property.2

def center : ↥(patch e r) := point T 0 0 zZero (by simpa using T.pos)

def expandPatch : (ContinuousMap.const _ (center T)).Homotopy (ContinuousMap.id _) where
  toFun z := point T (z.1.val * (localCoords e r z.2).1) (z.1.val * (localCoords e r z.2).2)
    ((scaleBound _ _).trans (baseDisk T z.2)) ((scaleBound _ _).trans_lt (fiberBall z.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply e.continuousOn.comp_continuous
    · fun_prop
    · intro x; exact source T ((scaleBound _ _).trans (baseDisk T x.2))
        ((scaleBound _ _).trans_lt (fiberBall x.2))
  map_zero_left := by
    intro x
    apply Subtype.ext; apply Subtype.ext
    simp [point,center]
  map_one_left := by
    intro x
    apply Subtype.ext; apply Subtype.ext
    simpa [point,localCoords] using e.right_inv x.property.1

open Frontier.RudolphProduct FreeAddCommGroup

omit T in
def oneDisk : disk2 := ⟨1,zOne⟩

omit T in
def expandDisk : (ContinuousMap.const disk2 oneDisk).Homotopy (ContinuousMap.id disk2) where
  toFun z := ⟨((1-z.1.val:ℝ):ℂ) + z.1.val * z.2.val,by
    change ‖((1-z.1.val:ℝ):ℂ) + z.1.val * z.2.val‖ ≤ 1
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr z.1.2.2),scaleNorm]
    have h : ‖z.2.val‖ ≤ 1 := z.2.property
    linarith [mul_le_mul_of_nonneg_left h z.1.2.1]⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; apply Subtype.ext; simp [oneDisk]
  map_one_left := by intro x; apply Subtype.ext; simp

def base : C(↥(puncture d e r),disk2) := ⟨fun x => ⟨(coords d e r x).1,baseDisk' T x⟩,by fun_prop⟩
omit T in
def normal (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) :
    C(↥(puncture d e r),ℂ) := ⟨fun x => (coords d e r x).2,by fun_prop⟩

def fromPair : C(↥disk2 × ↥(ann r), ↥(puncture d e r)) where
  toFun z := puncturedPoint T z.1.val z.2.val z.1.property z.2.property.2 z.2.property.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply e.continuousOn.comp_continuous
    · fun_prop
    · exact fun z => source T z.1.property z.2.property.2

theorem recover (x : ↥(puncture d e r)) :
    e ((base T x).val,normal d e r x) = x.val.val :=
  e.right_inv x.property.2.1

theorem productCoords : Coordinates r (base T) (normal d e r) (fromPair T) := by
  refine ⟨fun x => ⟨fiberNZ T x,fiberBall' x⟩,?_,?_,?_⟩
  · intro z
    exact Subtype.ext (congrArg Prod.fst (e.left_inv (source T z.1.property z.2.property.2)))
  · intro z
    exact congrArg Prod.snd (e.left_inv (source T z.1.property z.2.property.2))
  · intro x
    exact Subtype.ext (Subtype.ext (recover T x))

theorem punctureIntegral (a : ℝ) (ha : 0 < a) (har : a < r) (s : Bool) :
    ∃ (x : ↥(puncture d e r)) (t : Path x x), Integral t ∧
      (∀ u, (t u).val.val = e (1,(a:ℂ)*angle s u)) ∧ (∀ u, (t u).val.val ∈ sphere3) := by
  obtain ⟨x,t,ht,hp,hq⟩ := RudolphProduct.product _ _ _ (productCoords T)
    oneDisk ⟨expandDisk⟩ a ha har s
  refine ⟨x,t,ht,?_,?_⟩
  · intro u
    rw [← recover T (t u),hp,hq]
    rfl
  · intro u
    rw [← recover T (t u)]
    apply (T.sphere _ (source T (base T (t u)).property (fiberBall' (t u)))).mpr
    rw [hp]
    simp [oneDisk,circle1]

theorem ambientIntegral {x : ↥(puncture d e r)} {t : Path x x} (ht : Integral t) :
    Integral (t.map (RudolphMayer.left (outside d) (patch e r)).continuous) := by
  apply RudolphMayer.mayer (outside d) (patch e r) (openOutside T) (openPatch _ _)
    (cover T) (contract₁ _ expandBall) (contract₂ _ expandBall) t ht
  apply contract₁ _ (expandPatch T)
  rw [natural₁,boundary1,lift_apply_of]
  change push₀ _ (of (t 1) - of (t 0)) = 0
  rw [Path.source,Path.target,sub_self,map_zero]

theorem rawIntegral {x : ↥(puncture d e r)} {t : Path x x} (ht : Integral t) :
    Integral ((t.map (RudolphMayer.left (outside d) (patch e r)).continuous).map
      (toRaw d).continuous) := by
  apply retract (ambientIntegral T ht) (toRaw d) (toBall d) _ (fun _ => rfl) _ (fun _ => rfl)
  exact ContinuousMap.Homotopic.refl (ContinuousMap.id _)

omit T in
theorem angle_zero (s : Bool) : angle s 0 = 1 := by
  cases s <;> simp [angle]

omit T in
theorem meridian : Meridian_Stmt := by
  intro d e r T a ha har
  have hw : ‖(a : ℂ)‖ < r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]; exact har
  have h₀ := source T zOne hw
  let x : ↥(complement d) := ⟨e (1,(a:ℂ)), (T.ball _ h₀).mpr zOne,
    fun h => (Complex.ofReal_ne_zero.mpr ha.ne') ((T.section_iff _ h₀).mp h).2⟩
  refine ⟨x,(T.sphere _ h₀).mpr (by simp [circle1]),rfl,?_⟩
  intro s
  obtain ⟨y,t,ht,eq,hrim⟩ := punctureIntegral T a ha har s
  have he : toRaw d (RudolphMayer.left (outside d) (patch e r) y) = x := by
    apply Subtype.ext
    change y.val.val = e (1,(a:ℂ))
    have h := eq 0
    rw [Path.source,angle_zero,mul_one] at h
    exact h
  let u := (t.map (RudolphMayer.left (outside d) (patch e r)).continuous).map (toRaw d).continuous
  refine ⟨u.cast he.symm he.symm,eq,hrim,?_⟩
  have H : Integral u := rawIntegral T ht
  exact ⟨H.one,H.two⟩

end
end Frontier.RudolphMeridian
