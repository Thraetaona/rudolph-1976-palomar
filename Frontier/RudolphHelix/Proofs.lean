module

public import Frontier.RudolphHelix.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHelix
open Frontier.RudolphPhase Frontier.RudolphCircle Frontier.RudolphZSurface Set
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {i : C(Y,X)} {a : C(Circle,X)} {p : ℕ}

theorem part (cov : IsCoveringMap i) (emb : Topology.IsEmbedding a) (b : Fiber i a)
    (w : C(ℝ,Y)) (start : w 0 = b.val) (over : ∀ t, i (w t) = a (cis t))
    (y : Y) : JoinedIn (i ⁻¹' range a) b.val y ↔ y ∈ range w := by
  constructor
  · rintro ⟨g,hg⟩
    let d : C(I,↥(range a)) := ⟨fun u => ⟨i (g u),hg u⟩,by fun_prop⟩
    let q : C(I,Circle) := ⟨fun u => emb.toHomeomorph.symm (d u),by fun_prop⟩
    have eq (u : I) : a (q u) = i (g u) :=
      congrArg (fun v : range a => v.val) (emb.toHomeomorph.apply_symm_apply (d u))
    have e : q 0 = Circle.exp 0 := emb.injective (by rw [eq,g.source,Circle.exp_zero]; exact b.property)
    let l := Circle.isCoveringMap_exp.liftPath q 0 e
    let u : C(I,ℝ) := ⟨fun t => l t / (2 * Real.pi),by fun_prop⟩
    have z : u 0 = 0 := by simp [u,l,IsCoveringMap.liftPath_zero]
    have h (t) : cis (u t) = q t := by
      change Circle.exp (l t / _ * _) = _
      rw [div_mul_cancel₀ _ (by positivity)]
      exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts q 0 e) t
    have same := cov.eq_of_comp_eq (w.continuous.comp u.continuous) g.continuous
      (funext fun t => (over (u t)).trans ((congrArg a (h t)).trans (eq t))) 0
      (by simp [z,start])
    exact ⟨u 1,(congrFun same 1).trans g.target⟩
  rintro ⟨t,rfl⟩
  let g := PathConnectedSpace.somePath (0:ℝ) t
  exact ⟨(g.map w.continuous).cast start.symm rfl,fun u => ⟨_,(over (g u)).symm⟩⟩

theorem whole (cov : IsCoveringMap i) (w : Fiber i a → C(ℝ,Y)) (start : ∀ b, w b 0 = b.val)
    (over : ∀ b t, i (w b t) = a (cis t)) (y : Y) (hy : y ∈ i ⁻¹' range a) :
    ∃ b, y ∈ range (w b) := by
  obtain ⟨q,hq⟩ := hy
  let t := Complex.arg (q:ℂ) / (2*Real.pi)
  have e : i y = (a.comp cis) t := by
    rw [← hq]
    change a q = a (Circle.exp (_ / _ * _))
    rw [div_mul_cancel₀ _ (by positivity),Circle.exp_arg]
  obtain ⟨l,⟨hl,pl⟩,_⟩ := cov.existsUnique_continuousMap_lifts (a.comp cis) t y e
  let b : Fiber i a := ⟨l 0,by
    change i (l 0) = a 1
    simpa [cis_zero] using congrFun pl 0⟩
  have same := cov.eq_of_comp_eq (w b).continuous l.continuous
    (funext fun u => (over b u).trans (congrFun pl u).symm) 0 (start b)
  exact ⟨b,t,(congrFun same t).trans hl⟩

theorem periods (cov : IsCoveringMap i) (emb : Topology.IsEmbedding a) (hp : 0 < p)
    (w : C(ℝ,Y)) (over : ∀ t, i (w t) = a (cis t))
    (h : ∀ n : ℕ, w n = w 0 ↔ p ∣ n) (t u : ℝ) :
    w t = w u ↔ ((t-u)/p : ℝ) ∈ range Int.cast := by
  have np : (p:ℝ) ≠ 0 := by positivity
  have test (v : ℝ) (n : ℕ) : w (v+n) = w v ↔ p ∣ n := by
    have add (x : ℝ) : i (w (x+n)) = i (w x) := by
      rw [over,over,cis_add,show cis n = 1 from by exact_mod_cast cis_int n,mul_one]
    have iff (x y : ℝ) (eq : w (x+n) = w x) : w (y+n) = w y :=
      congrFun (cov.eq_of_comp_eq (show Continuous (fun z : ℝ => w (z+n)) from by fun_prop)
        w.continuous (funext add) x eq) y
    simpa [h] using (show w (v+n) = w v ↔ w (0+n:ℝ) = w 0 from ⟨iff v 0,iff 0 v⟩)
  have plus (v u : ℝ) (hu : u ≤ v) (eq : w v = w u) :
      ∃ d : ℕ, (d:ℝ) = (v-u)/p := by
    obtain ⟨m,hm⟩ := integer.mp (show cis (v-u) = 1 from by
      rw [cis_sub,div_eq_one]
      exact emb.injective (by rw [← over,← over,eq]))
    have pos : 0 ≤ m := by exact_mod_cast (show (0:ℝ) ≤ m by rw [← hm]; exact sub_nonneg.mpr hu)
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le pos
    push_cast at hm
    have hn : w (u+n) = w u := by rw [show u+(n:ℝ) = v from by linarith,eq]
    obtain ⟨d,hd⟩ := (test u n).mp hn
    refine ⟨d,?_⟩
    rw [hm,hd,Nat.cast_mul,mul_div_cancel_left₀ _ np]
  constructor
  · intro eq
    rcases le_total u t with ht|ht
    · obtain ⟨d,hd⟩ := plus t u ht eq
      exact ⟨d,by push_cast; exact hd⟩
    obtain ⟨d,hd⟩ := plus u t ht eq.symm
    exact ⟨-(d:ℤ),by push_cast; rw [hd,← neg_div,neg_sub]⟩
  rintro ⟨k,hk⟩
  rw [eq_div_iff np] at hk
  obtain ⟨d,hd⟩ := Int.eq_nat_or_neg k
  rcases hd with hd|hd
  · rw [hd] at hk
    push_cast at hk
    rw [show t = u+(↑(p*d):ℝ) by push_cast; nlinarith]
    exact (test u _).mpr (dvd_mul_right _ _)
  rw [hd] at hk
  push_cast at hk
  rw [show u = t+(↑(p*d):ℝ) by push_cast; nlinarith]
  exact ((test t _).mpr (dvd_mul_right _ _)).symm

theorem circles : Circles_Stmt := by
  intro X Y _ _ i a p cov emb hp step edge exactPeriod
  have ex (b : Fiber i a) : ∃ l : C(ℝ,Y), l 0 = b.val ∧ ∀ t, i (l t) = a (cis t) := by
    obtain ⟨l,⟨e,h⟩,_⟩ := cov.existsUnique_continuousMap_lifts (a.comp cis) 0 b.val
      (by rw [ContinuousMap.comp_apply,cis_zero]; exact b.property)
    exact ⟨l,e,congrFun h⟩
  choose w start over using ex
  have plus (b) (n : ℕ) : w b n = (step^[n] b).val := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      obtain ⟨g,hg⟩ := edge (step^[n] b)
      let v : C(I,Y) := ⟨fun u => w b (n+(u:ℝ)),by fun_prop⟩
      have same := cov.eq_of_comp_eq v.continuous g.continuous (by
        funext u
        change i (w b _) = i (g u)
        rw [over,cis_add,show cis n = 1 from by exact_mod_cast cis_int n,one_mul,hg]
        change a (Circle.exp _) = a (Circle.exp _)
        rw [mul_comm (u:ℝ)]) 0 (by simp [v,ih])
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      exact (congrFun same 1).trans g.target
  have per (b) := periods cov emb hp (w b) (over b)
    (fun n => by rw [plus,start,Subtype.val_inj]; exact exactPeriod b n)
  refine ⟨⟨w,start,over,plus,per,fun b => part cov emb b _ (start b) (over b),whole cov w start over,?_⟩⟩
  intro b c
  rw [part cov emb b (w b) (start b) (over b)]
  constructor
  · rintro ⟨t,ht⟩
    have e : cis t = 1 := emb.injective (by rw [← over,ht]; exact c.property)
    obtain ⟨k,rfl⟩ := integer.mp e
    let n := k.toNat + (p-1)*(-k).toNat
    have t : (n : ℝ) = (k:ℝ) + p * ((-k).toNat:ℝ) := by
      have h : (n:ℤ) = k + p * ((-k).toNat:ℤ) := by
        unfold n
        rw [Nat.cast_add,Nat.cast_mul,Int.ofNat_sub hp]
        push_cast
        rw [sub_mul,one_mul]; omega
      exact_mod_cast h
    refine ⟨n,Subtype.ext ?_⟩
    rw [← plus,← ht,per]
    exact ⟨(-k).toNat,by rw [t,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]; exact Int.cast_natCast _⟩
  rintro ⟨n,rfl⟩
  exact ⟨n,plus b n⟩

theorem angle : Angle_Stmt := by
  intro X Y _ _ i a p step cov inj hp C v s r n q over b joined last
  obtain ⟨d,hd⟩ := (C.part b _).mp joined
  have e : cis d = cis ((p:ℝ)^(2*r+1)*q) := by
    have eq := over b.val 1 b.property
    rw [← hd,C.proj,mul_one] at eq
    exact inj eq
  have eq (t) : v (C.walk b t) = C.walk b (t+d) := by
    refine congrFun (cov.eq_of_comp_eq (v.continuous.comp (C.walk b).continuous)
      (show Continuous (fun t => C.walk b (t+d)) from by fun_prop) ?_ 0 ?_) t
    · funext u
      change i (v (C.walk b u)) = i (C.walk b (u+d))
      rw [over _ _ (C.proj b u),C.proj,cis_add,e,mul_comm]
    simp [C.start,hd]
  have mul (m : ℕ) : v^[m] b.val = C.walk b (m*d) := by
    induction m with
    | zero => simp [C.start]
    | succ m ih => rw [Function.iterate_succ_apply',ih,eq,Nat.cast_succ,add_mul,one_mul]
  have np : (p:ℝ) ≠ 0 := by positivity
  refine ⟨d/p,⟨?_,?_⟩,fun t => by rw [mul_div_cancel₀ _ np,eq]⟩
  · rw [mul,← C.stepAt] at last
    obtain ⟨k,hk⟩ := (C.period b _ _).mp last
    rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff]
    refine ⟨k,?_⟩
    rw [zsmul_eq_mul,mul_one,hk,nsmul_eq_mul,Nat.cast_mul]
    ring
  rw [← AddCircle.coe_nsmul,← AddCircle.coe_nsmul,← sub_eq_zero,← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  obtain ⟨k,hk⟩ := integer.mp (show cis (d - (p:ℝ)^(2*r+1)*q) = 1 by rw [cis_sub,div_eq_one,e])
  refine ⟨k-n,?_⟩
  rw [zsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_natCast,← hk,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_pow,mul_sub,mul_div_cancel₀ _ np,mul_div_cancel₀ _ np]
  ring

end
end Frontier.RudolphHelix
