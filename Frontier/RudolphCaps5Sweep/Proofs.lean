module

public import Frontier.RudolphCaps5Sweep.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Sweep
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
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

open Complex

private theorem ordered {a : ℕ → ℂ} {e l b : ℕ} {xs ts : List Stage}
    (h : Chain a xs e l b ts) :
    (∀ t ∈ ts, t.after < e) ∧ ts.Pairwise (fun t u => u.after < t.after) := by
  induction ts generalizing xs e l b with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨st,more⟩ := h
    obtain ⟨lt,p⟩ := ih more
    refine ⟨?_,List.pairwise_cons.mpr ⟨lt,p⟩⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|q
    · exact st.drops
    exact (lt _ q).trans st.drops

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

set_option maxHeartbeats 1600000 in
theorem descend (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) →
    ∀ w A, Marked T (1/4) (velocity ts w) A →
    ∃ D, Marked (nest a ρ j d ts T) (1/4) w D ∧ IncAt A D e ∧
      (nest a ρ j d ts T) '' solid (1/4) ⊆ T '' solid (1/4) ∧
      Sweep D ts w (faceSet (nest a ρ j d ts T) (1/4)) {x | x.val ∉ outside T (1/4)} := by
  induction ts generalizing xs e l b j d with
  | nil =>
    have one : e = 1 := ch
    rw [one]
    filter_upwards with ρ
    intro T _ w A h
    refine ⟨A,h,⟨ContinuousMap.id _,⟨Function.injective_id,1,?_,?_⟩,fun _ => rfl⟩,
      Subset.rfl,fun _ => (0,0,0),fun _ _ x hx => False.elim (hx x.property),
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
    intro T ready w A ha
    rw [nest]
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    have hq := hp.trans st.positive.2
    have small := resized _ _ ready _ nz hrho.le
    have added := (satellite _ small _ _ hp hq st.primitive).1
    obtain ⟨B,hB,i,fix⟩ := widen (p := t.p) ready nz hrho.le hq ha
    obtain ⟨C,hC,j',M,k,hM,hc,ek,clear⟩ := insertHere small hp hq st.primitive hB (velocity ts w)
    obtain ⟨D,hD,inc,tiny',label,all,tr⟩ := next _ added w C hC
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
    refine ⟨D,hD,?_,tiny'.trans sub,fun x => if x.val ∈ outside U (1/4) then row t else label x,?_,?_⟩
    · have k' := composeAt (composeAt i j') inc
      rwa [mul_one,st.slope] at k'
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
      obtain ⟨g,hg,eg⟩ := inc
      have s' := RudolphHandles5Socket.shift hc hg
      rw [mul_one] at s'
      refine ⟨M,g.comp k,hM,s',postClear added.1 clear eg tiny',?_,?_⟩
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
      obtain ⟨F,f,hf,mf,cf,inside,cover⟩ := tr us u vs eq.2
      refine ⟨F,f,hf,mf,cf,?_,?_⟩
      · intro y
        have no : (f y).val ∉ outside U (1/4) := (inside y).2
        exact ⟨(ite_eq_right no).trans (inside y).1,fun h => no (le h)⟩
      intro l clk x _ no mark
      have new : x.val ∉ outside U (1/4) := fun ex => diff u mem (mark.symm.trans (ite_eq_left ex))
      exact cover l (tail l clk) x new no ((ite_eq_right new).symm.trans mark)

theorem sweep : Sweep_Stmt := by
  intro m a ts ht
  filter_upwards [descend ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)] with ρ h
  have init := (base.2 (1/4) (by norm_num) (by norm_num)).2.1
  obtain ⟨A,a',_,go⟩ := RudolphBookBasis.move (r := 1/4) (by norm_num) (by norm_num) (velocity ts 0)
  obtain ⟨B,b',⟨j,inc,ej⟩,_,label,all,tr⟩ := h _ init 0 A a'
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
  refine ⟨B,b',label,fun s clk x _ ne => all s clk x (exclude s clk x ne) ne,?_⟩
  intro xs t ys eq
  obtain ⟨D,e,hD,site,cl,tag,cov⟩ := tr xs t ys eq
  exact ⟨D,e,hD,site,cl,fun y => ⟨(tag y).1,mem_univ _⟩,
    fun s clk x _ ne => cov s clk x (exclude s clk x ne) ne⟩

theorem rooted {T ts} {A : Book ↥(outside T (1/4))} (h : Locked A ts) : Rooted A ts 0 := by
  obtain ⟨label,_,f⟩ := h
  refine ⟨label,?_⟩
  intro xs t ys eq
  obtain ⟨C,e,pat,inc,cl,marks,_⟩ := f xs t ys eq
  exact ⟨C,e,pat,inc,cl,marks⟩

theorem transport : Transport_Stmt := by
  rintro T U s h tr A B ts pres H
  refine ⟨?_,RudolphHandles5Nest.sign tr pres (rooted H)⟩
  obtain ⟨label,all,tag⟩ := H
  have moved (s) (y) (ne : ¬ Turns B s y) : ¬ Turns A s (h.symm y) := by
    intro e
    apply ne
    unfold Turns at e ⊢
    have k := pres.2 s (h.symm y)
    rwa [e,h.apply_symm_apply] at k
  let j : C(↥(outside T (1/4)),↥(outside U (1/4))) := ⟨h,h.continuous⟩
  have ii : Inc A B 1 j := by
    refine ⟨h.injective,1,?_,?_⟩
    · intro x
      rw [pow_one,one_mul]
      exact pres.1 x
    intro t x
    rw [Nat.cast_one,div_one]
    exact pres.2 t x
  refine ⟨label ∘ h.symm,fun s clk x _ ne => all s clk _ (mem_univ _) (moved s x ne),?_⟩
  intro xs t ys eq
  obtain ⟨C,e,pat,inc,cl,marks,cov⟩ := tag xs t ys eq
  have new := RudolphHandles5Socket.shift inc ii
  rw [one_mul] at new
  refine ⟨C,j.comp e,pat,new,?_,fun x => ⟨?_,mem_univ _⟩,?_⟩
  · intro x hx
    obtain ⟨op,av⟩ := cl x hx
    refine ⟨post e j h.isEmbedding op ?_,?_⟩
    · have hr : range j = univ := Set.range_eq_univ.mpr h.surjective
      rw [hr,interior_univ]
      exact mem_univ _
    rintro ⟨u,hu,eu⟩
    have len : ‖u.2‖ = 1/4 := le_antisymm hu (le_of_not_gt (fun lt =>
      (h (e x)).property.2 ⟨u,lt,eu⟩))
    have eq' := (tr.1 (e x) (RudolphSignedBook.flip s u) len).mpr (by
      rw [show RudolphSignedBook.flip s (RudolphSignedBook.flip s u) = u by cases s <;> simp [RudolphSignedBook.flip]]
      exact eu.symm)
    exact av ⟨RudolphSignedBook.flip s u,hu,eq'.symm⟩
  · change label (h.symm (h (e x))) = _
    rw [h.symm_apply_apply]
    exact (marks x).1
  intro s clk y _ ne lbl
  obtain ⟨x,hx⟩ := cov s clk (h.symm y) (mem_univ _) (moved s y ne) lbl
  exact ⟨x,(congrArg h hx).trans (h.apply_symm_apply y)⟩

end
end Frontier.RudolphCaps5Sweep
