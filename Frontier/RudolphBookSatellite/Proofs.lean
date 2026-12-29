module

public import Frontier.RudolphBookSatellite.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth
namespace Frontier.RudolphBookSatellite

variable {T : Chart} {r : ℝ} {p q : ℕ}

theorem rim (h : Tube T r) {x : Point} (hx : x ∈ solid r) :
    T x ∈ outside T r ↔ ‖x.2‖ = r := by
  constructor
  · intro u
    exact le_antisymm hx (le_of_not_gt fun lt => u.2 ⟨x,lt,rfl⟩)
  · intro e
    refine ⟨h.round hx,?_⟩
    rintro ⟨y,hy,eq⟩
    change ‖y.2‖ < r at hy
    rw [h.inj hy.le hx eq,e] at hy
    exact lt_irrefl _ hy

theorem merge {U : Set Point} {S : Set E} (h : Tube T r)
    (sub : U ⊆ solid r) (cu : IsCompact U)
    (cover : S = outside T r ∪ T '' U)
    {b : ℝ} {m : ℕ} (A : Book ↥(outside T r)) (B : Book ↥(outside T r))
    (C : Book ↥U) (ha : Marked T r b A) (hb : Scales A m B)
    (hc : ∀ y, ‖y.val.2‖ = r → C.phase y = direction y.val.2 ^ m ∧
      ∀ t, (C.flow.go (t,y)).val = roll b (t/m) y.val) :
    IsCompact S ∧ ∃ D : Book ↥S, RudolphBookGlue.Reads B Subtype.val D ∧
      RudolphBookGlue.Reads C (fun x => T x.val) D := by
  let _ : CompactSpace ↥(outside T r) := isCompact_iff_compactSpace.mp h.compact
  let _ : CompactSpace ↥U := isCompact_iff_compactSpace.mp cu
  let j := fun x : ↥U => T x.val
  have cj : Continuous j := continuousOn_iff_continuous_domRestrict.mp (h.cont.mono sub)
  have hj : Function.Injective j := fun x y e =>
    Subtype.ext (h.inj (sub x.property) (sub y.property) e)
  have compat : Compatible B Subtype.val C j := by
    intro x y e
    change x.val = T y.val at e
    have d := (rim h (sub y.property)).mp (e ▸ x.property)
    obtain ⟨k,l⟩ := ha x y.val d e
    obtain ⟨v,w⟩ := hc y d
    refine ⟨by rw [hb.1,k,v],?_⟩
    intro t
    unfold j
    rw [hb.2,l,w]
  apply glue B C Subtype.val j continuous_subtype_val cj Subtype.val_injective hj compat
  rw [cover,Subtype.range_val]
  congr 1
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩

theorem in_tube (hp : 0 < p) (q : ℕ) {x : Point} (hx : x ∈ solid (1/2)) :
    normal p q x ∈ solid 4 := (normal_value hp q hx).2.le.trans (by norm_num)

theorem shell_cover (h : Tube T 4) (hp : 0 < p) (cop : p.Coprime q) :
    outside (cable T p q) (1/4) = outside T 4 ∪ T '' shell p q := by
  ext z
  constructor
  · intro hz
    by_cases e : z ∈ T '' {u | ‖u.2‖ < 4}
    · obtain ⟨x,hx,rfl⟩ := e
      change ‖x.2‖ < 4 at hx
      refine Or.inr ⟨x,⟨hx.le,?_⟩,rfl⟩
      change 1/4 ≤ ‖value p q x‖
      by_contra! bad
      obtain ⟨y,hy⟩ := onto hp cop (x := x) (bad.le.trans (by norm_num))
      exact hz.2 ⟨(y,value p q x),bad,congrArg T hy⟩
    exact Or.inl ⟨hz.1,e⟩
  · rintro (u|⟨x,hx,rfl⟩)
    · refine ⟨u.1,?_⟩
      rintro ⟨y,hy,rfl⟩
      change ‖y.2‖ < 1/4 at hy
      have k := (normal_value hp q (x := y) (hy.le.trans (by norm_num))).2
      exact u.2 ⟨normal p q y,k.trans (by norm_num),rfl⟩
    · refine ⟨h.round hx.1,?_⟩
      rintro ⟨y,hy,he⟩
      change ‖y.2‖ < 1/4 at hy
      have mem : y ∈ solid (1/2) := hy.le.trans (by norm_num)
      have eq := h.inj (in_tube hp q mem) hx.1 he
      have k : 1/4 ≤ ‖value p q x‖ := hx.2
      rw [← eq,(normal_value hp q mem).1] at k
      exact hy.not_ge k

theorem build (h : Ready T 4) (hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q) (b : ℝ) :
    IsCompact (outside (cable T p q) (1/4)) ∧
    ∃ D, Marked (cable T p q) (1/4) b D ∧ Glued T p q b D := by
  obtain ⟨A,ha⟩ := h.2 (p/q:ℝ)
  obtain ⟨B,hb⟩ := (scale A).2 p hp
  obtain ⟨cs,ready⟩ := flow p q hp hq cop
  obtain ⟨C,hc⟩ := ready b
  obtain ⟨c,D,ld,rd⟩ := merge h.1 inter_subset_left cs (shell_cover h.1 hp cop) A B C ha hb hc.edge
  refine ⟨c,D,?_,A,B,C,ha,hb,hc,ld,rd⟩
  intro x y hy he
  have mem : y ∈ solid (1/2) := hy.le.trans (by norm_num)
  have hs : normal p q y ∈ shell p q := by
    refine ⟨in_tube hp q mem,?_⟩
    change 1/4 ≤ ‖value p q (normal p q y)‖
    rw [(normal_value hp q mem).1,hy]
  let u : ↥(shell p q) := ⟨_,hs⟩
  obtain ⟨l,r⟩ := rd u x he
  obtain ⟨k,m⟩ := (returns _ _ hp hq b C hc).2 u y hy rfl
  refine ⟨l.trans k,fun t => ?_⟩
  exact (r t).trans (congrArg T (m t))

theorem satellite : Cable_Stmt := by
  intro T h p q hp hq cop
  have k := build h hp hq cop
  have sub : solid (1/4) ⊆ solid (1/2) := fun x hx =>
    (show ‖x.2‖ ≤ 1/4 from hx).trans (by norm_num)
  have maps : MapsTo (normal p q) (solid (1/4)) (solid 4) :=
    fun _ hx => in_tube hp q (sub hx)
  refine ⟨⟨⟨by norm_num,h.1.cont.comp ((normal_cont p q).mono sub) maps,?_,
    h.1.round.comp maps,(k 0).1⟩,?_⟩,fun b => (k b).2⟩
  · exact h.1.inj.comp ((injective hp cop).mono sub) maps
  · intro b
    obtain ⟨D,l,_⟩ := (k b).2
    exact ⟨D,l⟩

def band (a r : ℝ) := solid r ∩ {x | a ≤ ‖x.2‖}

theorem band_book {a r : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ B : Book ↥(band a r), (∀ x, B.phase x = direction x.val.2) ∧
      ∀ t x, (B.flow.go (t,x)).val = roll b t x.val := by
  have nz (x : ↥(band a r)) : x.val.2 ≠ 0 :=
    norm_pos_iff.mp (ha.trans_le x.property.2)
  let P : C(↥(band a r),Circle) := ⟨fun x => direction x.val.2,
    direction_cont continuous_subtype_val.snd nz⟩
  have mem (t : ℝ) (x : ↥(band a r)) : roll b t x.val ∈ band a r := by
    change ‖(roll b t x.val).2‖ ≤ r ∧ a ≤ ‖(roll b t x.val).2‖
    rw [roll_norm]
    exact x.property
  let F : C(ℝ × ↥(band a r),↥(band a r)) := ⟨fun u => ⟨_,mem u.1 u.2⟩,by
    apply Continuous.subtype_mk
    unfold roll
    fun_prop⟩
  refine ⟨⟨P,⟨F,fun _ => Subtype.ext (roll_start _ _),
    fun _ _ _ => Subtype.ext (roll_add _ _ _ _)⟩,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  intro t x
  exact direction_mul _ (nz x)

theorem shrink_cover (h : Tube T r) {a : ℝ} (ha : a ≤ r) :
    outside T a = outside T r ∪ T '' band a r := by
  ext z
  constructor
  · intro hz
    by_cases e : z ∈ T '' {u | ‖u.2‖ < r}
    · obtain ⟨x,hx,rfl⟩ := e
      change ‖x.2‖ < r at hx
      exact Or.inr ⟨x,⟨hx.le,show a ≤ ‖x.2‖ from le_of_not_gt fun lt => hz.2 ⟨x,lt,rfl⟩⟩,rfl⟩
    exact Or.inl ⟨hz.1,e⟩
  · rintro (u|⟨x,hx,rfl⟩)
    · refine ⟨u.1,?_⟩
      rintro ⟨y,hy,rfl⟩
      exact u.2 ⟨y,lt_of_lt_of_le hy ha,rfl⟩
    · refine ⟨h.round hx.1,?_⟩
      rintro ⟨y,hy,e⟩
      change ‖y.2‖ < a at hy
      rw [h.inj (hy.le.trans ha) hx.1 e] at hy
      exact hy.not_ge hx.2

theorem shrink (h : Ready T r) {a : ℝ} (ha : 0 < a) (le : a ≤ r) : Ready T a := by
  have k (b : ℝ) : IsCompact (outside T a) ∧ ∃ D, Marked T a b D := by
    obtain ⟨A,hA⟩ := h.2 b
    obtain ⟨C,hc,mc⟩ := band_book (r := r) ha b
    have cb : IsCompact (band a r) := (solid_compact r).inter_right
      (isClosed_le continuous_const continuous_snd.norm)
    have same : Scales A 1 A := ⟨fun _ => (pow_one _).symm,fun _ _ => by simp⟩
    obtain ⟨k,D,_,rd⟩ := merge (U := band a r) h.1 inter_subset_left cb (shrink_cover h.1 le) A A C hA same
      (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
    refine ⟨k,D,?_⟩
    intro x y hy he
    let u : ↥(band a r) := ⟨y,hy.le.trans le,hy.ge⟩
    obtain ⟨l,n⟩ := rd u x he
    exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩
  have sub : solid a ⊆ solid r := fun x hx => le_trans (show ‖x.2‖ ≤ a from hx) le
  exact ⟨⟨ha,h.1.cont.mono sub,h.1.inj.mono sub,h.1.round.mono_left sub,(k 0).1⟩,
    fun b => (k b).2⟩

theorem reframe (h : Ready T r) {U : Chart} {a : ℝ}
    {s : ℂ} (ns : s ≠ 0) (eq : a * ‖s‖ = r)
    (defn : ∀ x, U x = T (x.1,s*x.2)) : Ready U a := by
  let muls := fun x : Point => (x.1,s*x.2)
  have e : U = T ∘ muls := funext defn
  have hp := norm_pos_iff.mpr ns
  have ha : 0 < a := pos_of_mul_pos_left (eq ▸ h.1.pos : 0 < a * ‖s‖) hp.le
  have norm (x : Point) : ‖(muls x).2‖ = ‖x.2‖ * ‖s‖ := by
    simp only [muls,norm_mul,mul_comm]
  have maps : MapsTo muls (solid a) (solid r) := by
    intro x hx
    change ‖(muls x).2‖ ≤ r
    rw [norm,← eq]
    exact mul_le_mul_of_nonneg_right hx hp.le
  have inj : Function.Injective muls := fun x y he =>
    Prod.ext (show (muls x).1 = (muls y).1 from congrArg Prod.fst he)
      (mul_left_cancel₀ ns (show (muls x).2 = (muls y).2 from congrArg Prod.snd he))
  have cover : outside U a = outside T r := by
    unfold outside
    congr 1
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨muls x,?_,(defn x).symm⟩
      change ‖(muls x).2‖ < r
      rw [norm,← eq]
      exact mul_lt_mul_of_pos_right hx hp
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(x.1,x.2/s),?_,?_⟩
      · change ‖x.2/s‖ < a
        rw [norm_div,div_lt_iff₀ hp,eq]
        exact hx
      rw [defn]
      simp [mul_div_cancel₀ _ ns]
  have cm : Continuous muls := by unfold muls; fun_prop
  refine ⟨⟨ha,e ▸ h.1.cont.comp cm.continuousOn maps,
    e ▸ h.1.inj.comp inj.injOn maps,e ▸ h.1.round.comp maps,cover ▸ h.1.compact⟩,?_⟩
  intro b
  obtain ⟨A,hA⟩ := h.2 b
  let v : ↥(outside U a) ≃ₜ ↥(outside T r) := Homeomorph.setCongr cover
  let F : C(ℝ × ↥(outside U a),↥(outside U a)) :=
    ⟨fun x => v.symm (A.flow.go (x.1,v x.2)),by fun_prop⟩
  have start (x) : F (0,x) = x := by simp [F,A.flow.start]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by simp [F,A.flow.add]
  let P : C(↥(outside U a),Circle) := ⟨fun x => A.phase (v x) / direction s,by fun_prop⟩
  have adv (t x) : P (F (t,x)) = cis t * P x := by
    simp [P,F,A.advance,mul_div_assoc]
  refine ⟨⟨P,⟨F,start,add⟩,adv⟩,?_⟩
  intro x y hy he
  obtain ⟨k,l⟩ := hA (v x) (muls y) (by rw [norm,hy,eq]) (he.trans (defn _))
  refine ⟨?_,?_⟩
  · change A.phase (v x) / direction s = direction y.2
    rw [k,div_eq_iff_eq_mul]
    apply Circle.ext
    have ny := norm_pos_iff.mp (hy.symm ▸ ha : 0 < ‖y.2‖)
    change (direction (s*y.2) : ℂ) = _
    rw [direction_val (mul_ne_zero ns ny),Circle.coe_mul,direction_val ns,direction_val ny,
      norm_mul,ofReal_mul,div_mul_div_comm,mul_comm y.2,mul_comm (‖y.2‖:ℂ)]
  · intro t
    change (A.flow.go (t,v x)).val = _
    rw [l,defn]
    simp only [roll,muls,mul_left_comm]

theorem resized : Resize_Stmt := by
  intro T r h s ns le
  exact reframe (shrink h (mul_pos (by norm_num) (norm_pos_iff.mpr ns)) le) ns rfl
    (fun _ => rfl)

end Frontier.RudolphBookSatellite
end
