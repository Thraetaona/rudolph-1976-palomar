module

public import Frontier.RudolphTower9.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphTower9
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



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


open Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7QSigned
  Frontier.RudolphSurface7UJoint Frontier.RudolphReturn7F

open Frontier.RudolphSurface7VRound Frontier.RudolphWide9 Frontier.RudolphPanel9
theorem centerDetail : ∀ b, ∃ A, Marked initial (1/4) b A ∧ Core A ∧
    Rotational A (faceSet initial (1/4)) ∧ (∀ x, A.phase x = direction x.val.2) ∧
    ∀ t x, (A.flow.go (t,x)).val = rotate b t x.val := by
  intro b
  obtain ⟨A,hA,rd,go⟩ := RudolphBookBasis.move (r := 1/4) (by norm_num) (by norm_num) b
  refine ⟨A,hA,?_,RudolphReturn7G.basis rd go,rd,go⟩
  intro z
  let r (t : I) := radial (1/4) 1 t
  let u (y : I × Circle) : Point := (y.2,(r y.1:ℂ)*z)
  have hb (t : I) : 1/4 ≤ r t ∧ r t ≤ 1 := bounds (by norm_num) _
  have hp (t : I) : 0 < r t := lt_of_lt_of_le (by norm_num) (hb t).1
  have mem (y : I × Circle) : initial (u y) ∈ outside initial (1/4) := by
    rw [RudolphBookBasis.cover (by norm_num : (1:ℝ)/4 < 1)]
    have hd : 1 - normSq (u y).2 ≥ 0 := by
      rw [normSq_eq_norm_sq,show ‖(u y).2‖ = r y.1 from length (hp _).le _]
      nlinarith [hb y.1,hp y.1]
    constructor
    · change normSq (Real.sqrt (1 - normSq (u y).2) • ((u y).1 : ℂ)) + normSq (u y).2 = 1
      rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,
        Real.sq_sqrt hd,sub_add_cancel]
    change 1/4 ≤ ‖(r y.1:ℂ)*z‖
    rw [length (hp _).le]
    exact (hb _).1
  let H : C(I × Circle,↥(outside initial (1/4))) :=
    ⟨fun y => ⟨_,mem y⟩,by
      apply Continuous.subtype_mk
      unfold initial RudolphLongitude.chart u r radial
      fun_prop⟩
  refine ⟨H,?_,?_,?_⟩
  · intro x
    change initial (u (0,x)) = _
    simp [RudolphSurface7LBand.ring,u,r,radial]
  · intro x
    change initial (u (1,x)) = _
    simp [initial,RudolphLongitude.chart,u,r,radial,normSq_eq_norm_sq]
  intro y
  rw [rd,rd]
  change direction ((r y.1:ℂ)*z) = direction ((r 0:ℂ)*z)
  rw [dir (hp _),dir (hp _)]

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

set_option maxHeartbeats 1600000 in
theorem descend (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) →
    ∀ w A, Marked T (1/4) (velocity ts w) A → Rotational A (faceSet T (1/4)) →
    ∃ D, Marked (nest a ρ j d ts T) (1/4) w D ∧ IncAt A D e ∧
      (nest a ρ j d ts T) '' solid (1/4) ⊆ T '' solid (1/4) ∧
      Rotational D (faceSet (nest a ρ j d ts T) (1/4)) ∧
      Detailed a ρ j d T D ts ∧
      Tracks a ρ j d T D ts w (faceSet (nest a ρ j d ts T) (1/4)) {x | x.val ∉ outside T (1/4)} := by
  induction ts generalizing xs e l b j d with
  | nil =>
    have one : e = 1 := ch
    rw [one]
    filter_upwards with ρ
    intro T _ w A h sep
    refine ⟨A,h,⟨ContinuousMap.id _,⟨Function.injective_id,1,?_,?_⟩,fun _ => rfl⟩,
      Subset.rfl,sep,⟨by ext x; simp [nest],by intro us t vs eq; simp at eq⟩,fun _ => (0,0,0),fun _ _ x hx => False.elim (hx x.property),
        fun _ _ _ eq => by simp at eq⟩
    · intro x
      rw [pow_one,one_mul]
      rfl
    intro t x
    rw [Nat.cast_one,div_one]
    rfl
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
    intro T ready w A ha sep
    rw [nest]
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    have hq := hp.trans st.positive.2
    have small := resized _ _ ready _ nz hrho.le
    have added := (satellite _ small _ _ hp hq st.primitive).1
    obtain ⟨B,hB,i,⟨fix,sB,Bd⟩,belt⟩ := RudolphBelt9.widen (p := t.p) ready nz hrho.le hq ha sep
    obtain ⟨C,hC,j',sC,M,k,hM,hc,ek,clear⟩ := RudolphReturn7H.insert small hp hq st.primitive hB sB (velocity ts w)
    obtain ⟨D,hD,inc,tiny',sD,detail,label,all,tr⟩ := next _ added w C hC sC
    let S := resize T (ratio a d t * (ρ:ℂ)^(t.β-j))
    let U := cable S t.p t.q
    obtain ⟨sub,le⟩ := enclosure (T := T) (q := t.q) hrho hp
    have tail (s) (clk : Clock (t::ts) s) : Clock ts s := fun u hu =>
      clk _ (List.mem_cons_of_mem t hu)
    have diff (u) (hu : u ∈ ts) : row u ≠ row t := by
      have lt := (ordered more).1 u hu
      exact fun he => lt.ne (congrArg Prod.fst he)
    have notIn : row t ∉ spine ts := by
      intro mem
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact diff u hu eq
    have here := RudolphPanel9.divide ready nz hrho.le hp st.primitive
    have run := RudolphPanel9.layerReads ready nz hrho.le hp hq st.primitive hB belt j' hM hc ek
    refine ⟨D,hD,?_,tiny'.trans sub,sD,?_,fun x => if x.val ∈ outside U (1/4) then row t else label x,?_,?_⟩
    · have k' := composeAt (composeAt i j') inc
      rwa [mul_one,st.slope] at k'
    · constructor
      · rw [detail.1,here.2.2.2.1]
        ext z
        constructor
        · rintro ((old|now)|⟨us,u,vs,eq,mem⟩)
          · exact Or.inl old
          · exact Or.inr ⟨[],t,ts,rfl,now⟩
          exact Or.inr ⟨t::us,u,vs,congrArg (List.cons t) eq,mem⟩
        rintro (old|⟨us,u,vs,eq,mem⟩)
        · exact Or.inl (Or.inl old)
        cases us with
        | nil =>
          simp only [List.nil_append,List.cons.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact Or.inl (Or.inr mem)
        | cons s us =>
          simp only [List.cons_append,List.cons.injEq] at eq
          obtain ⟨rfl,eq⟩ := eq
          exact Or.inr ⟨us,u,vs,eq,mem⟩
      intro us u vs eq
      cases us with
      | cons s us =>
        simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,eq⟩ := eq
        exact detail.2 us u vs eq
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨g,⟨_,c,ph,go⟩,eg⟩ := inc
        obtain ⟨d,read⟩ := run
        refine ⟨here,c * d ^ t.after,?_⟩
        intro y hy
        obtain ⟨x,ex,px,gx⟩ := read y hy
        refine ⟨g x,(eg x).trans ex,?_,?_⟩
        · rw [ph,px,pow_one,mul_pow,mul_assoc]
        intro big v
        rw [go,eg,gx big,Nat.cast_one,div_one]
        rfl
    · intro s clk x _ no
      dsimp only
      split
      · simp [spine]
      next ht =>
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _
          (List.mem_toFinset.mp (all s (tail s clk) x ht no)))
    intro us u vs eq
    cases us with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have carry := composeAt j' inc
      obtain ⟨g,hg,eg⟩ := inc
      have s' := RudolphHandles5Socket.shift hc hg
      rw [mul_one] at s'
      refine ⟨M,g.comp k,hM,s',postClear added.1 clear eg tiny',
        fun x => (eg _).trans (ek x),fun z => RudolphSurface7LBand.push carry (Bd z),?_,?_⟩
      · intro y
        have inc' : (g (k y)).val ∈ outside U (1/4) := by rw [eg]; exact (k y).property
        refine ⟨ite_eq_left inc',?_⟩
        change (g (k y)).val ∉ outside T (1/4)
        rw [eg,ek]
        exact fun bad => bad.2 ⟨(y.val.1,_),smallTube hrho (u := y.val) y.property.1,rfl⟩
      intro s clk x hx no mark
      have old : x.val ∈ outside U (1/4) := by
        by_contra ex
        dsimp only at mark
        rw [ite_eq_right ex] at mark
        exact notIn (mark ▸ all s (tail s clk) x ex no)
      obtain left|⟨y,hy,ey⟩ := (Set.ext_iff.mp (shell_cover small.1 hp st.primitive) _).mp old
      · obtain ⟨f,hf,ef⟩ := composeAt j' ⟨g,hg,eg⟩
        have div : t.after * t.p * t.q ∣ s := by rw [mul_assoc]; exact clk _ List.mem_cons_self
        have xp := delay hf (mul_pos st.lower hp) div ⟨x.val,left⟩ (fix _ hx)
        rw [show f ⟨_,left⟩ = x from Subtype.ext (ef _)] at xp
        exact (no xp).elim
      refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
      rw [ContinuousMap.comp_apply,eg,ek]
      exact ey
    | cons s us =>
      simp only [List.cons_append,List.cons.injEq] at eq
      have mem : u ∈ ts := by rw [eq.2]; simp
      have same : t = s := eq.1
      subst s
      obtain ⟨F,f,hf,mf,cf,ef,bf,inside,cover⟩ := tr us u vs eq.2
      refine ⟨F,f,hf,mf,cf,ef,bf,?_,?_⟩
      · intro y
        have no : (f y).val ∉ outside U (1/4) := (inside y).2
        exact ⟨(ite_eq_right no).trans (inside y).1,fun h => no (le h)⟩
      intro l clk x _ no mark
      have new : x.val ∉ outside U (1/4) := fun ex => diff u mem (mark.symm.trans (ite_eq_left ex))
      exact cover l (tail l clk) x new no ((ite_eq_right new).symm.trans mark)

theorem tower : Tower_Stmt := by
  intro m a ts ht
  filter_upwards [descend ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)] with ρ h
  have init := (base.2 (1/4) (by norm_num) (by norm_num)).2.1
  obtain ⟨A,a',fill,sa,rd,go⟩ := centerDetail (velocity ts 0)
  obtain ⟨B,b',⟨j,inc,ej⟩,_,sb,detail,label,all,tr⟩ := h _ init 0 A a' sa
  have exclude (s) (clk : Clock ts s) (x) (ne : ¬ Turns B s x) : x.val ∉ outside initial (1/4) := by
    intro old
    let y : ↥(outside initial (1/4)) := ⟨x.val,old⟩
    have eq : j y = x := Subtype.ext (ej _)
    apply ne
    rw [← eq]
    cases ts with
    | nil =>
      have em : m = 1 := ht.1
      apply delay inc (em.symm ▸ Nat.zero_lt_one) (q := 1) (by rw [em];simp)
      apply Subtype.ext
      rw [go,RudolphBookBasis.rotate,velocity,mul_zero,cis_zero,RudolphCaps5Band.integral,Circle.coe_one,one_mul,one_mul]
    | cons t ts =>
      have st := ht.1.1
      have hp : 0 < t.p := lt_of_lt_of_le (by decide : 0 < 2) st.positive.1
      have hq := hp.trans st.positive.2
      have div : m * t.q ∣ s := by rw [← st.slope,mul_assoc]; exact clk _ List.mem_cons_self
      apply delay inc (st.lower.trans st.drops) div
      apply Subtype.ext
      rw [go,RudolphBookBasis.rotate,velocity,mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (t.q:ℝ) ≠ 0),
        RudolphCaps5Band.integral,RudolphCaps5Band.integral,Circle.coe_one,one_mul,one_mul]
  refine ⟨B,b',⟨⟨fun z => RudolphSurface7LBand.push (A := A) (m := m) ⟨j,inc,ej⟩ (fill z),label,fun s clk x _ ne => all s clk x (exclude s clk x ne) ne,?_⟩,sb⟩,detail,A,a',⟨j,inc,ej⟩,rd,go⟩
  intro xs t ys eq
  obtain ⟨D,e,hD,site,cl,ef,bf,tag,cov⟩ := tr xs t ys eq
  exact ⟨D,e,hD,site,cl,ef,bf,fun y => ⟨(tag y).1,mem_univ _⟩,
    fun s clk x _ ne => cov s clk x (exclude s clk x ne) ne⟩




end Frontier.RudolphTower9
end
