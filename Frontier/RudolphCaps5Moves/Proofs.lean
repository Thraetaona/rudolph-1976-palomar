module

public import Frontier.RudolphCaps5Moves.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Moves
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

open Frontier.RudolphCaps5Arcs Frontier.RudolphTowers Frontier.RudolphEnds4

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {i : C(Y,X)} {p n : ℕ} {L : Forest n} {v : Y ≃ₜ Y}

theorem single {a b : C(Circle,X)} {u : Part i a} {w : Part i b}
    {side : Bool} {g h : C(Circle,Y)} (cov : IsCoveringMap i) (atRoot : ∀ z, b z = b 1 → z = 1)
    (pg : Param p side u g) (ph : Param p side w h) (q : Circle)
    (ov : ∀ y z, i y = a z → i (v y) = b (q * z))
    (r : ℝ) (qr : q * cis (winding p side*r) = 1)
    (m : v (g (cis r)) ∈ w.val) :
    ∃ d : Circle, ∀ z, v (g z) = h (d*z) := by
  rw [← ph.2.1] at m
  obtain ⟨z,hz⟩ := m
  obtain ⟨t,rfl⟩ := onto z
  have e : cis (winding p side*t) = 1 := by
    apply atRoot
    rw [← ph.2.2,hz,ov _ _ (pg.2.2 _),qr]
  have eq : cis (winding p side * (t-r)) = q := by
    rw [mul_sub,cis_sub,e,div_eq_iff_eq_mul,qr]
  refine ⟨cis (t-r),?_⟩
  have he := cov.eq_of_comp_eq (v.continuous.comp g.continuous)
    (show Continuous (fun z => h (cis (t-r)*z)) from by fun_prop) (by
      funext z
      obtain ⟨u,rfl⟩ := onto z
      change i (v (g (cis u))) = i (h (cis (t-r) * cis u))
      rw [ov _ _ (pg.2.2 _),← cis_add,ph.2.2,mul_add,cis_add,eq]) (cis r) (by
        change v (g _) = h (cis (t-r)*cis r)
        rw [← cis_add,sub_add_cancel,hz])
  exact congrFun he

theorem atOne {a : C(Circle,X)} {step : Fiber i a → Fiber i a}
    (L : Circles i a p step) (b : Fiber i a) (hp : 0 < p) :
    ∀ z, a z = a 1 → z = 1 := by
  intro z
  obtain ⟨u,rfl⟩ := onto z
  intro hz
  let w : Fiber i a := ⟨L.walk b u,(L.proj b u).trans hz⟩
  obtain ⟨n,hn⟩ := (L.orbit b w).mp ((L.part b _).mpr ⟨u,rfl⟩)
  have h : L.walk b u = L.walk b n := by rw [L.stepAt,hn]
  obtain ⟨k,hk⟩ := (L.period b _ _).mp h
  rw [eq_div_iff (by positivity : (p:ℝ) ≠ 0)] at hk
  exact integer.mpr ⟨k*p+n,by push_cast; linarith⟩

theorem movesAux {a : Rims L X} {m : ℕ}
    (cov : IsCoveringMap i)
    (sep : ∀ j c d c' d' z w, a j c d z = a j c' d' w → c = c' ∧ d = d')
    (hp : 0 < p)
    (lift : ∀ j c d, ∃ step, Nonempty (Circles i (a j c d) p step))
    (acts : ∀ j c d, ∃ c' q, ∀ y z, i y = a j c d z → i (v y) = a j c' d (q * z))
    (per : ∀ j c d, ∀ y ∈ i ⁻¹' range (a j c d), v^[m] y = y) :
    Nonempty (Charts p i a v m) := by
  choose step L0 using lift
  let supply j c d := charts hp (Classical.choice (L0 j c d))
  have mk (k : Keys i a) : ∃ g, Param p k.2.2.1 k.2.2.2 g :=
    (supply _ _ _).2 _ _
  choose g coord using mk
  have mem (k : Keys i a) z : g k z ∈ k.2.2.2.val := by rw [← (coord k).2.1]; exact mem_range_self _
  have unique (k t : Keys i a) (eq : k.1 = t.1) {y : Y}
      (h1 : y ∈ k.2.2.2.val) (h2 : y ∈ t.2.2.2.val) : k = t := by
    obtain ⟨j,c,d,U⟩ := k
    obtain ⟨j',c',d',W⟩ := t
    change j = j' at eq
    subst j'
    obtain ⟨z,hz⟩ := sub (U := U) h1
    obtain ⟨w,hw⟩ := sub (U := W) h2
    obtain ⟨rfl,rfl⟩ := sep j c d c' d' z w (hz.trans hw.symm)
    have e : U = W := same h1 h2
    rw [e]
  have shift (k : Keys i a) : ∃ t : Keys i a, ∃ δ : Circle, t.1 = k.1 ∧
      ∀ z, v (g k z) = g t (δ*z) := by
    obtain ⟨j,c,d,U⟩ := k
    let k : Keys i a := ⟨j,c,d,U⟩
    obtain ⟨c',q,ov⟩ := acts j c d
    obtain ⟨z,hz⟩ := onto q⁻¹
    let r := z / winding p d
    have qr : q * cis (winding p d*r) = 1 := by
      rw [show winding p d*r = z from mul_div_cancel₀ _ (neq hp d),hz,mul_inv_cancel]
    have h1 : i (v (g k (cis r))) = a j c' d 1 := by
      rw [ov _ _ ((coord k).2.2 r)]
      exact congrArg (a j c' d) qr
    have hv : v (g k (cis r)) ∈ i ⁻¹' range (a j c' d) := ⟨1,h1.symm⟩
    obtain ⟨W,mW⟩ := (supply j c' d).1 _ hv
    let t : Keys i a := ⟨j,c',d,W⟩
    obtain ⟨δ,eq⟩ := single cov (atOne (Classical.choice (L0 j c' d))
      ⟨_,h1⟩ hp) (coord k) (coord t) q ov r qr mW
    exact ⟨t,δ,rfl,eq⟩
  choose next δ node law using shift
  refine ⟨⟨g,coord,next,δ,node,law,?_,?_⟩⟩
  · intro k
    constructor
    · intro eq
      refine ⟨_,mem k 1,?_⟩
      rw [law,eq]
      exact mem _ _
    rintro ⟨y,hy,vy⟩
    rw [← (coord k).2.1] at hy
    obtain ⟨z,rfl⟩ := hy
    rw [law] at vy
    exact unique _ _ (node k) (mem _ _) vy
  intro k
  have iter (r : ℕ) : (next^[r] k).1 = k.1 ∧ ∃ z, v^[r] (g k 1) = g (next^[r] k) z := by
    induction r with
    | zero => exact ⟨rfl,1,rfl⟩
    | succ r ih =>
      obtain ⟨hn,z,hz⟩ := ih
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hz,law]
      exact ⟨(node _).trans hn,_,rfl⟩
  obtain ⟨hn,z,hz⟩ := iter m
  rw [per _ _ _ _ (sub (mem k 1))] at hz
  exact unique _ _ hn (mem _ z) (hz ▸ mem k 1)

theorem moves : Moves_Stmt := by
  intro X Y _ _ i p n m L v a hp cov sep lift act per
  exact movesAux cov sep hp lift act per

theorem hitJoined {a : C(Circle,X)} {U : Part i a} (h : Hit v U) :
    ∃ y ∈ i ⁻¹' range a, JoinedIn (i ⁻¹' range a) y (v y) := by
  obtain ⟨_,b,rfl⟩ := U
  obtain ⟨y,(hy : JoinedIn _ b.val y),hv⟩ := h
  exact ⟨y,hy.target_mem,hy.symm.trans hv⟩

theorem centers : Centers_Stmt := by
  intro X Y E Q _ _ _ _ p s r n m prime _ T K M _ _ _ L f l i a v P cov inj maps avoid agreed h
  have each (j : ↥(returning L f l)) (c : Fin (L.copies j.val)) (d : Bool) :=
    hits (θ := P.angle j.val c d) (side := d) cov (inj j.val c d)
      (maps _ j.property c d) (agreed _ j.property c d)
  choose e rule using each
  let put (x : Center P) : Keys i a :=
    ⟨x.1.val,x.2.1,x.2.2.1,(e x.1 x.2.1 x.2.2.1 x.2.2.2).val⟩
  let embed (x : Center P) : {k // h.next k = k} :=
    ⟨put x,(h.closed _).mpr (e x.1 x.2.1 x.2.2.1 x.2.2.2).property⟩
  have bij : Function.Bijective embed := by
    constructor
    · rintro ⟨⟨j,hj⟩,c,d,b⟩ ⟨⟨j',hj'⟩,c',d',b'⟩ he
      have eq := congrArg Subtype.val he
      change (⟨j,c,d,(e ⟨j,hj⟩ c d b).val⟩ : Keys i a) =
        ⟨j',c',d',(e ⟨j',hj'⟩ c' d' b').val⟩ at eq
      obtain rfl := (Sigma.mk.inj eq).1
      have e1 := sigma_mk_injective eq
      obtain rfl := (Sigma.mk.inj e1).1
      have e2 := sigma_mk_injective e1
      obtain rfl := (Sigma.mk.inj e2).1
      have e3 := sigma_mk_injective e2
      have eq' : b = b' := (e ⟨j,hj⟩ c d).injective (Subtype.ext e3)
      subst b'
      rfl
    rintro ⟨⟨j,c,d,U⟩,closed⟩
    have hit : Hit v U := (h.closed _).mp closed
    obtain ⟨y,hy,hv⟩ := hitJoined hit
    have hj := (avoid j c d y hy).2 hv
    obtain ⟨x,hx⟩ := (e ⟨j,hj⟩ c d).surjective ⟨U,hit⟩
    refine ⟨⟨⟨j,hj⟩,c,d,x⟩,Subtype.ext ?_⟩
    change (⟨j,c,d,(e ⟨j,hj⟩ c d x).val⟩ : Keys i a) = _
    rw [hx]
  refine ⟨Equiv.ofBijective embed bij,fun x => ⟨?_,rfl,rfl⟩⟩
  have ang := rule x.1 x.2.1 x.2.2.1 x.2.2.2 (h.param (put x)) (h.coord (put x)) 1
  rw [h.shift,show h.next (put x) = put x from (embed x).property,mul_one,mul_one] at ang
  exact (h.coord (put x)).1 ang

end
end Frontier.RudolphCaps5Moves
