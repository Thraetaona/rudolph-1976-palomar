module

public import Frontier.RudolphSmoothBranch.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSmoothBranch
noncomputable section

theorem support : Support_Stmt := by
  intro m a y r h e hem he
  by_contra bad
  have div (k : ℕ) (hk : a k ≠ 0) : e ∣ k := by
    by_contra hn
    exact bad ⟨k, hk, hn⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / e)
  have hz : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp _ (by omega)
  let u := ((r/2 : ℝ) : ℂ)
  have hr := h.radius
  have hu : ‖u‖ = r/2 := by
    rw [show u = ((r/2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have nz : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; linarith)
  have su : ‖u‖ < r := hu.trans_lt (by linarith)
  have sv : ‖ζ * u‖ < r := by
    rw [norm_mul, hz.norm'_eq_one (by omega), one_mul]
    exact su
  have hs : (fun k => a k * (ζ*u)^k) = (fun k => a k * u^k) := by
    funext k
    by_cases hk : a k = 0
    · simp [hk]
    rw [mul_pow, (hz.pow_eq_one_iff_dvd k).mpr (div k hk), one_mul]
  have hv := h.series _ sv
  rw [hs] at hv
  have xy : (ζ*u)^m = u^m := by rw [mul_pow, (hz.pow_eq_one_iff_dvd m).mpr hem, one_mul]
  have eq := h.embedded _ _ sv su xy (hv.unique (h.series _ su))
  exact hz.ne_one he (mul_right_cancel₀ nz (eq.trans (one_mul u).symm))

/-- The accumulated first-difference mass is divisible by e². This lets
the correction to the raw second slope be visibly divisible by p. -/
private structure History (xs : List Stage) (e acc : ℕ) : Prop where
  divides : ∀ z ∈ xs, e ∣ z.before - z.after
  mass : ∀ d : ℕ, d ∣ e → earlier xs d * d = e^2 * acc

private lemma advance {xs : List Stage} {e acc : ℕ} (h : History xs e acc)
    (t : Stage) (g p b : ℕ) (ep : g * p = e)
    (be : g * b = t.β) (h1 : t.before = e) (h2 : t.after = g) :
    History (xs ++ [t]) g (p^2 * acc + (p-1)*b) := by
  have gd : g ∣ e := ⟨p, ep.symm⟩
  have hd : g ∣ e - g := Nat.dvd_sub gd (dvd_refl _)
  constructor
  · intro z hz
    obtain hzx | hzt := List.mem_append.mp hz
    · exact gd.trans (h.divides z hzx)
    · rw [List.mem_singleton.mp hzt,h1,h2]
      exact hd
  · intro d dg
    have he : earlier (xs ++ [t]) d = earlier xs d + (e - g)/d * t.β := by
      simp [earlier,h1,h2]
    have hx : (e-g)/d * t.β * d = (e-g)*t.β := by
      rw [mul_right_comm, Nat.div_mul_cancel (dg.trans hd)]
    rw [he,add_mul,h.mass d (dg.trans gd),hx,← ep,← be]
    rw [show g*p-g = g*(p-1) by rw [Nat.mul_sub, mul_one]]
    ring

private lemma extend {m : ℕ} {a : ℕ → ℂ} (prim : Primitive m a) (e : ℕ) :
    ∀ (xs : List Stage) (last base acc : ℕ), 0 < e → e ∣ m →
      (∀ k ≤ last, a k ≠ 0 → e ∣ k) → 0 < base →
      e * base = e * acc + last → History xs e acc →
      ∃ ts, Chain a xs e last base ts ∧ (ts.map Stage.p).prod = e := by
  classical
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro xs last base acc he hem below hb inv hist
    by_cases h1 : e = 1
    · exact ⟨[], h1, h1.symm⟩
    have hx := prim e hem (by omega)
    let β := Nat.find hx
    have hb' : a β ≠ 0 ∧ ¬ e ∣ β := Nat.find_spec hx
    have first (k : ℕ) (hk : k < β) (hn : a k ≠ 0) : e ∣ k := by
      by_contra hn'
      exact Nat.find_min hx hk ⟨hn, hn'⟩
    have rise : last < β := lt_of_not_ge fun hk => hb'.2 (below _ hk hb'.1)
    let g := e.gcd β
    have ge : g ∣ e := Nat.gcd_dvd_left _ _
    have gb : g ∣ β := Nat.gcd_dvd_right _ _
    have hg : 0 < g := Nat.gcd_pos_of_pos_left β he
    have gl : g < e := lt_of_le_of_ne (Nat.le_of_dvd he ge) (by
      intro hge
      exact hb'.2 (hge ▸ gb))
    let p := e/g
    let b := β/g
    let q := b + p*acc
    have ep : g * p = e := Nat.mul_div_cancel' ge
    have be : g * b = β := Nat.mul_div_cancel' gb
    have hp : 2 ≤ p := by
      by_contra hf
      have lo := Nat.mul_le_mul_left g (show p ≤ 1 by omega)
      rw [ep,mul_one] at lo
      omega
    have linked : g*q = β + e*acc := by
      unfold q
      rw [mul_add,be,← mul_assoc,ep]
    have enc : earlier xs e = e*acc := by
      apply Nat.eq_of_mul_eq_mul_right he
      rw [hist.mass e (dvd_refl e)]
      ring
    have step : g*q + last = e*base + β := by rw [linked,inv]; omega
    have growth : p*base < q := by
      apply Nat.lt_of_mul_lt_mul_left (a := g)
      rw [← mul_assoc,ep]
      omega
    have hq : p < q := lt_of_le_of_lt
      (by simpa using Nat.mul_le_mul_left p hb) growth
    have cop : p.Coprime q := (Nat.coprime_add_mul_left_right p b acc).mpr
      (Nat.coprime_div_gcd_div_gcd hg)
    let t : Stage := ⟨e,g,β,p,q⟩
    have valid : Step a xs e last base t :=
      ⟨rfl,hb'.1,hb'.2,first,rise,rfl,hg,gl,ep,by rw [enc]; exact linked,
       hist.divides,cop,⟨hp,hq⟩,step,growth⟩
    have lower (k : ℕ) (hk : k ≤ β) (hn : a k ≠ 0) : g ∣ k := by
      rcases hk.eq_or_lt with hk | hk
      · rw [hk]; exact gb
      exact ge.trans (first k hk hn)
    let acc' := p^2*acc + (p-1)*b
    have eq : g*(p*q) = g*acc' + β := by
      rw [← be, ← mul_add]
      congr 1
      change p * (b + p * acc) = p^2 * acc + (p-1)*b + b
      have hp' : (p-1)*b + b = p*b := by
        rw [← Nat.succ_mul, show (p-1).succ = p by omega]
      rw [add_assoc _ ((p-1)*b) b, hp']
      ring
    have hist' : History (xs ++ [t]) g acc' :=
      advance hist t g p b ep be rfl rfl
    obtain ⟨ts, chain, prod⟩ := ih g gl _ β (p*q) acc' hg (ge.trans hem) lower
      (Nat.mul_pos (by omega) (by omega)) eq hist'
    refine ⟨t::ts, ⟨valid,chain⟩, ?_⟩
    rw [List.map_cons,List.prod_cons,prod]
    exact (Nat.mul_comm p g).trans ep

theorem build : Build_Stmt := by
  intro m a hm init prim
  have hist : History [] m 0 := by
    constructor
    · simp
    · simp [earlier]
  have below (k : ℕ) (hk : k ≤ m) (hn : a k ≠ 0) : m ∣ k := False.elim (hn (init k hk))
  obtain ⟨ts,chain,prod⟩ := extend prim m [] m 1 0 hm (dvd_refl m) below
    Nat.one_pos (by simp) hist
  refine ⟨ts,chain,prod,?_⟩
  cases ts with
  | nil => simp only [List.map_nil,List.prod_nil] at prod; simp [← prod]
  | cons t ts =>
    have hs : Step a [] m m 1 t := chain.1
    have h1 := hs.drops
    have h2 := hs.lower
    simp [show m ≠ 1 by omega]

theorem branch : Branch_Stmt := by
  intro m a y r h
  exact build m a h.positive h.order (support m a y r h)

end
end Frontier.RudolphSmoothBranch
