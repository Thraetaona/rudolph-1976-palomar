module

public import Frontier.RudolphHandles5Socket.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Socket

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond

open Complex Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p q m n : ℕ}

/- Strengthened forms of Handle4Bond and BookScale. -/
theorem shift : Shift_Stmt := by
  rintro X Y _ _ p q m n C D E i j ⟨hi,c,h,u,r⟩ ⟨hj,d,k,v⟩
  refine ⟨hj.comp hi,d*c^n,?_,?_,?_⟩
  · intro x
    simp only [ContinuousMap.comp_apply,k,h,mul_pow,← pow_mul,mul_comm m n,mul_assoc]
  · intro t x
    simp only [ContinuousMap.comp_apply,v,u,div_div,Nat.cast_mul]
  intro t
  obtain ⟨a,ha,ea⟩ := r t
  have mem (x : ↥(D.phase ⁻¹' {c * cis t ^ m})) :
      E.phase (j x.val) = d*c^n * cis t ^ (n*m) := by
    rw [k,show D.phase x.val = c * cis t ^ m from x.property,mul_pow,← pow_mul,
      mul_comm m n,mul_assoc]
  let f : C(↥(D.phase ⁻¹' {c * cis t ^ m}),↥(E.phase ⁻¹' {d*c^n * cis t ^ (n*m)})) :=
    ⟨fun x => ⟨j x.val,mem x⟩,by fun_prop⟩
  refine ⟨f.comp a,pushNull f ha,?_⟩
  intro x
  obtain ⟨y,hy,ey⟩ := ea x
  exact ⟨y,hy,congrArg j ey⟩


theorem composeAt {T U V r s t} {A : Book ↥(outside T r)} {B : Book ↥(outside U s)}
    {C : Book ↥(outside V t)} (a : IncAt A B m) (b : IncAt B C n) : IncAt A C (n*m) := by
  obtain ⟨i,⟨hi,c,h,u⟩,mi⟩ := a
  obtain ⟨j,⟨hj,d,k,v⟩,mj⟩ := b
  refine ⟨j.comp i,⟨hj.comp hi,d*c^n,?_,?_⟩,fun x => (mj _).trans (mi x)⟩
  · intro x
    simp only [ContinuousMap.comp_apply,k,h,mul_pow,← pow_mul,mul_comm m n,mul_assoc]
  · intro t x
    simp only [ContinuousMap.comp_apply,v,u,div_div,Nat.cast_mul]

theorem incAt {T U r s} {A B : Book ↥(outside T r)} {D : Book ↥(outside U s)}
    (h : Scales A n B) (rd : RudolphBookGlue.Reads B Subtype.val D)
    (mm : ∀ x : ↥(outside T r), x.val ∈ outside U s) : IncAt A D n := by
  let j : C(↥(outside T r),↥(outside U s)) :=
    ⟨fun x => ⟨x.val,mm x⟩,by fun_prop⟩
  refine ⟨j,⟨fun _ _ e => Subtype.ext (congrArg (fun y : ↥(outside U s) => y.val) e),1,?_,?_⟩,fun _ => rfl⟩
  · intro x
    rw [one_mul,(rd x (j x) rfl).1,h.1]
  · intro t x
    exact Subtype.ext (((rd x (j x) rfl).2 t).trans (congrArg Subtype.val (h.2 t x)))

theorem shrinkHere {T r} (h : Ready T r) {a : ℝ} (ha : 0 < a) (le : a ≤ r)
    {b A} (hA : Marked T r b A) :
    ∃ D, Marked T a b D ∧ IncAt A D 1 := by
  obtain ⟨C,hc,mc⟩ := band_book (r := r) ha b
  have cb : IsCompact (band a r) := (solid_compact r).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have cov := shrink_cover h.1 le
  obtain ⟨_,D,ld,rd⟩ := merge (U := band a r) h.1 inter_subset_left cb cov A A C hA (identity A)
    (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
  refine ⟨D,?_,incAt (identity A) ld
    (fun x => (Set.ext_iff.mp cov _).mpr (Or.inl x.property))⟩
  intro x y hy he
  let u : ↥(band a r) := ⟨y,hy.le.trans le,hy.ge⟩
  obtain ⟨l,n⟩ := rd u x he
  exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩

theorem reframeHere {T r} (h : Ready T r) {U : Chart} {a : ℝ}
    {s : ℂ} (ns : s ≠ 0) (eq : a * ‖s‖ = r)
    (defn : ∀ x, U x = T (x.1,s*x.2)) {b A} (hA : Marked T r b A) :
    ∃ D, Marked U a b D ∧ IncAt A D 1 := by
  let muls := fun x : Point => (x.1,s*x.2)
  have hp := norm_pos_iff.mpr ns
  have ha : 0 < a := pos_of_mul_pos_left (eq ▸ h.1.pos : 0 < a * ‖s‖) hp.le
  have norm (x : Point) : ‖(muls x).2‖ = ‖x.2‖ * ‖s‖ := by
    simp only [muls,norm_mul,mul_comm]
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
  let v : ↥(outside U a) ≃ₜ ↥(outside T r) := Homeomorph.setCongr cover
  let F : C(ℝ × ↥(outside U a),↥(outside U a)) :=
    ⟨fun x => v.symm (A.flow.go (x.1,v x.2)),by fun_prop⟩
  have start (x) : F (0,x) = x := by simp [F,A.flow.start]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by simp [F,A.flow.add]
  let P : C(↥(outside U a),Circle) := ⟨fun x => A.phase (v x) / direction s,by fun_prop⟩
  have adv (t x) : P (F (t,x)) = cis t * P x := by
    simp [P,F,A.advance,mul_div_assoc]
  refine ⟨⟨P,⟨F,start,add⟩,adv⟩,?_,⟨v.symm,v.symm.continuous⟩,⟨v.symm.injective,
    (direction s)⁻¹,?_,?_⟩,fun _ => rfl⟩
  case refine_2 =>
    intro x
    change P (v.symm x) = _
    simp [P,div_eq_mul_inv,mul_comm]
  case refine_3 =>
    intro t x
    change F (t,v.symm x) = v.symm (A.flow.go (t/(1:ℕ),x))
    simp [F]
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


theorem resizeHere : Resize_Stmt := by
  intro T r h s ns le b A ma
  have hp := mul_pos (by norm_num : (0:ℝ) < 4) (norm_pos_iff.mpr ns)
  obtain ⟨B,mb,e⟩ := shrinkHere h hp le ma
  obtain ⟨D,md,d⟩ := reframeHere (shrink h hp le) (U := resize T s) (a := 4)
    ns rfl (fun _ => rfl) mb
  exact ⟨D,md,by simpa using composeAt e d⟩


theorem clearAt {T : Chart} (h : Tube T 4) (hp : 0 < p) (cop : p.Coprime q)
    {e : C(↥(shell p q),↥(outside (cable T p q) (1/4)))}
    (he : ∀ x, (e x).val = T x.val) : Clear e (faceSet (cable T p q) (1/4)) := by
  intro x hx
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    have nz : (e x).val ∉ outside T 4 := by
      rw [he,RudolphBookSatellite.rim h x.property.1]
      exact hx.1
    have ht := ((h.compact.isClosed.isOpen_compl).preimage
      (continuous_subtype_val (p := fun z => z ∈ outside (cable T p q) (1/4)))).mem_nhds
      (x := e x) nz
    filter_upwards [ht] with y hy
    have cov := (Set.ext_iff.mp (shell_cover h hp cop) y.val).mp y.property
    obtain ⟨u,hu,eu⟩ := cov.resolve_left hy
    exact ⟨⟨u,hu⟩,Subtype.ext ((he _).trans eu)⟩
  rintro ⟨y,hy,ey⟩
  rw [he] at ey
  have sm : y ∈ solid (1/2) := le_trans hy (by norm_num : (1:ℝ)/4 ≤ 1/2)
  have same := h.inj (in_tube hp q sm) x.property.1 ey
  have eq := (normal_value hp q sm).1
  rw [same] at eq
  exact hx.2 (le_antisymm (by rw [eq];exact hy) x.property.2)

set_option maxHeartbeats 750000 in
theorem insertHere : Insert_Stmt := by
  intro T h p q hp hq cop A ha b
  obtain ⟨B,hb⟩ := (scale A).2 p hp
  obtain ⟨cs,ready⟩ := flow p q hp hq cop
  obtain ⟨C,hc⟩ := ready b
  obtain ⟨_,D,ld,rd⟩ := merge (U := shell p q) h.1 inter_subset_left cs (shell_cover h.1 hp cop) A B C ha hb hc.edge
  have cover := shell_cover h.1 hp cop
  have sub : MapsTo T (shell p q) (outside (cable T p q) (1/4)) := by
    intro x hx
    rw [cover]
    exact Or.inr ⟨x,hx,rfl⟩
  have ss : shell p q ⊆ solid 4 := inter_subset_left
  have L := incAt hb ld
    (fun x => (Set.ext_iff.mp cover _).mpr (Or.inl x.property))
  let e : C(↥(shell p q),↥(outside (cable T p q) (1/4))) :=
    ⟨fun x => ⟨T x.val,sub x.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp (h.1.cont.mono ss)).subtype_mk _⟩
  have R : Site C D 1 e := by
    refine ⟨fun x y ex => Subtype.ext (h.1.inj (ss x.property) (ss y.property)
      (congrArg Subtype.val ex)),1,?_,?_,?_⟩
    · intro x
      rw [pow_one,one_mul]
      exact (rd x _ rfl).1
    · intro t x
      rw [Nat.cast_one,div_one]
      exact Subtype.ext ((rd x _ rfl).2 t)
    intro v
    let z := cis (v/p)
    let u (x : Circle) : Point := (x,(4:ℂ)*z)
    have nr (x) : ‖(u x).2‖ = 4 := by simp [u]
    let g : C(Circle,↥(outside T 4)) :=
      ⟨fun x => ⟨T (u x),(rim h.1 (nr x).le).mpr (nr x)⟩,
        (h.1.cont.comp_continuous (by unfold u;fun_prop) (fun x => (nr x).le)).subtype_mk _⟩
    have k (x) : A.phase (g x) = z := by
      rw [(ha _ _ (nr x) rfl).1,show (u x).2 = (4:ℂ)*z from rfl]
      rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,direction_pos (Circle.coe_ne_zero _) (by norm_num)]
      exact Circle.ext (by rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one])
    let l : C(Circle,↥(A.phase ⁻¹' {z})) := ⟨fun x => ⟨g x,k x⟩,by fun_prop⟩
    let X := ↥(A.phase ⁻¹' {z})
    have incl (x : X) : x.val.val ∈ outside (cable T p q) (1/4) := by
      rw [cover]
      exact Or.inl x.val.property
    have clk (x : X) : D.phase ⟨_,incl x⟩ = 1 * cis v ^ (1:ℕ) := by
      rw [(ld x.val _ rfl).1,hb.1,show A.phase x.val = z from x.property,pow_one,one_mul]
      exact turn_div _ hp
    let i : C(X,↥(D.phase ⁻¹' {1 * cis v ^ (1:ℕ)})) :=
      ⟨fun x => ⟨⟨_,incl x⟩,clk x⟩,by unfold X; fun_prop⟩
    let r : C(Circle,Circle) := ⟨fun x => cis (v/q)*x,by fun_prop⟩
    have ok := (RudolphHandle4Tube.fills h.1 ha z l (fun _ => rfl)).2 i
    have cyc : boundary1 (push₁ r (of turn.toContinuousMap)) = 0 := by
      rw [natural₁,boundary1,lift_apply_of]
      change push₀ _ (of (turn 1) - of (turn 0)) = _
      rw [Path.target,Path.source,sub_self,map_zero]
    refine ⟨(i.comp l).comp r,chain _ _ (ContinuousMap.Homotopic.refl _) ok _ cyc,?_⟩
    intro x
    have hx : u (r x) ∈ shell p q := by
      refine ⟨(nr _).le,?_⟩
      change 1/4 ≤ ‖value p q (u (r x))‖
      rw [value,cutoff_zero (by rw [nr]; norm_num),ofReal_zero,zero_mul,sub_zero,norm_pow,nr]
      exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1) (one_le_pow₀ (by norm_num))
    exact ⟨⟨_,hx⟩,Prod.ext rfl (mul_comm _ _),rfl⟩
  refine ⟨D,?_,L,C,e,hc,R,fun _ => rfl,clearAt h.1 hp cop (fun _ => rfl)⟩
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



end Frontier.RudolphHandles5Socket
end
