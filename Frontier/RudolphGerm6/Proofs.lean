module

public import Frontier.RudolphGerm6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphGerm6
open Function Filter Topology Set Frontier.RudolphSplit6
variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] {w : Z → Z} {x : Z}

private theorem model {u : Z → ℂ} {f : ℂ → ℂ} (cw : Continuous w) (fix : w x = x)
    (eq : ∀ᶠ y in 𝓝 x, u (w y) = f (u y)) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, u (w^[n] y) = f^[n] (u y) := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    have t : Tendsto w (𝓝 x) (𝓝 x) := by simpa only [fix] using (cw.continuousAt (x := x)).tendsto
    filter_upwards [t.eventually ih,eq] with y h g
    rw [iterate_succ_apply,iterate_succ_apply,h,g]

private theorem inject {u : Z → ℂ} {S : Set Z} {f : ℂ → ℂ} {a : ℂ} (cu : ContinuousAt u x)
    (hs : S ∈ 𝓝 x) (inj : InjOn u S) (df : HasStrictDerivAt f a (u x)) (ne : a ≠ 0) :
    ∃ T ∈ 𝓝 x, InjOn (f ∘ u) T := by
  let I := df.localInverse f a (u x) ne
  have left : ∀ᶠ y in 𝓝 x, I (f (u y)) = u y := cu.tendsto.eventually (df.eventually_left_inverse ne)
  refine ⟨S ∩ {y | I (f (u y)) = u y},inter_mem hs left,?_⟩
  intro b hb c hc eq
  exact inj hb.1 hc.1 (hb.2.symm.trans ((congrArg I eq).trans hc.2))

theorem localReturn : Local_Stmt := by
  intro Z _ w m x cw hm per c t ht
  obtain ⟨u,S,f,a,cu,hs,inj,df,eq⟩ := c
  have h := isPeriodicPt_minimalPeriod w x
  have fx : f (u x) = u x := eq.self_of_nhds.symm.trans (congrArg u h)
  obtain ⟨k,hk⟩ := (show IsPeriodicPt w t x from ht).minimalPeriod_dvd
  have one : ∀ᶠ y in 𝓝 x, u (w^[t] y) = (f^[k]) (u y) := by
    rw [hk,iterate_mul]
    exact model (cw.iterate _) h eq k
  have fire := df.iterate (u x) fx k
  have start := iterate_fixed fx k
  by_cases unit : a^k = 1
  · left
    let F := f^[k]
    let H := fun z => ∑ j ∈ Finset.range m, F^[j] z
    have dh : HasStrictDerivAt H (∑ j ∈ Finset.range m, (a^k)^j) (u x) :=
      HasStrictDerivAt.fun_sum (A := fun j => F^[j]) fun j _ => fire.iterate (u x) start j
    have nz : (∑ j ∈ Finset.range m, (a^k)^j) ≠ 0 := by simp [unit,hm.ne']
    obtain ⟨T,mem,i⟩ := inject cu hs inj dh nz
    have loop : ∀ᶠ y in 𝓝 x, F^[m] (u y) = u y := by
      filter_upwards [model (cw.iterate t) ht one m] with y hy
      rw [← show u ((w^[t])^[m] y) = F^[m] (u y) from hy,← iterate_mul,mul_comm,iterate_mul]
      exact congrArg u (iterate_fixed (per y) t)
    have ret : Tendsto (w^[t]) (𝓝 x) (𝓝 x) := by
      simpa only [ht] using ((cw.iterate t).continuousAt (x := x)).tendsto
    filter_upwards [ret mem,mem,loop,one] with y hy hyt fix link
    apply i hy hyt
    change H (u (w^[t] y)) = H (u y)
    rw [link]
    have tel := Finset.sum_range_sub' (fun j => F^[j] (u y)) m
    rw [Finset.sum_sub_distrib,fix,iterate_zero_apply,sub_self] at tel
    exact (sub_eq_zero.mp tel).symm
  right
  obtain ⟨T,mem,i⟩ := inject cu hs inj (fire.sub (hasStrictDerivAt_id _)) (sub_ne_zero.mpr unit)
  filter_upwards [mem,one] with y hy link fix
  apply i hy (mem_of_mem_nhds mem)
  rw [fix] at link
  simp only [comp_apply,Pi.sub_apply,id_eq,← link,start,sub_self]

theorem powers : Powers_Stmt := by
  intro X _ _ A g m compact cg ht hm order coord k t
  let w := ht.restrict g A A
  have cw : Continuous w := (cg.comp continuous_subtype_val).subtype_mk _
  have sem : Semiconj (Subtype.val : A → X) w g := fun _ => rfl
  have per : ∀ y, w^[m] y = y := fun y => Subtype.ext ((sem.iterate_right m y).trans (order y y.property))
  let F : Set ↥A := {y | w^[k*t] y = y}
  have cf : IsClosed F := isClosed_eq (cw.iterate _) continuous_id
  have alt (x : A) (hx : x ∈ F) (h : x ∉ interior F) : ∀ᶠ y in 𝓝 x, y ∈ F → y = x := by
    exact (localReturn cw hm per (coord x) (k*t) hx).resolve_left (fun e => h (mem_interior_iff_mem_nhds.mpr e))
  have cl : IsClosed (interior F) := by
    apply isClosed_iff_frequently.mpr
    intro x freq
    by_contra no
    have fix := isClosed_iff_frequently.mp cf x (freq.mono (fun _ h => interior_subset h))
    obtain ⟨y,hy,eq⟩ := (freq.and_eventually (alt x fix no)).exists
    exact no ((eq (interior_subset hy)) ▸ hy)
  let _ := isCompact_iff_compactSpace.mp compact
  have fin : (F \ interior F).Finite := by
    apply (cf.sdiff isOpen_interior).isCompact.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (alt x hx.1 hx.2)
    refine ⟨U,op,Set.ext fun y => ⟨fun p => sub p.1 p.2.1,?_⟩⟩
    rintro rfl
    exact ⟨mem,hx⟩
  have iff (y : A) : (g^[k])^[t] y.val = y.val ↔ y ∈ F := by
    rw [← iterate_mul,← sem.iterate_right (k*t) y,Subtype.val_inj]
    rfl
  exact ⟨interior F,⟨cl,isOpen_interior⟩,fun y h => (iff y).mpr (interior_subset h),
    fin.subset (fun y h => ⟨(iff y).mp h.1,h.2⟩)⟩

end Frontier.RudolphGerm6
end
