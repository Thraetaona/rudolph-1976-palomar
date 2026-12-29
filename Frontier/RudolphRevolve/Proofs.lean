module

public import Frontier.RudolphRevolve.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRevolve
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
  {W : FiberBundleCore X X G} {A : Set X} {k : W.TotalSpace → ℝ}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}
  {F : Motion ↥A} {l : G →+ ℤ} {u : G}
  {D : Return F Z h (AddMonoidHom.id ℤ) 1 x} {R : Return F W k l u x}
  {i : C(Slice W A k,Slice Z A h)} {y : Slice Z A h}

theorem path : Path_Stmt := by
  intro X G _ _ _ x W A k Z h F l u D R i y moves g S member stable a localA step run n
  induction n with
  | zero =>
    refine ⟨(Path.refl y).cast (by rw [zero_smul,map_zero,zeroAct]) rfl,fun _ => member,?_⟩
    intro b
    refine ⟨(Path.refl b.val).cast (by rw [zero_smul,zeroAct]) rfl,fun _ => ?_⟩
    exact b.property
  | succ n ih =>
    obtain ⟨v,inside,lift⟩ := ih
    let r := (v.map (D.act (l g)).continuous).trans a
    have src : D.act (l ((n+1) • g)) y = D.act (l g) (D.act (l (n • g)) y) := by
      rw [succ_nsmul',map_add,D.mul]
    refine ⟨r.cast src rfl,fun t => ?_,?_⟩
    · change r t ∈ S
      unfold r
      rw [Path.trans_apply]
      split
      · exact stable (inside _)
      · exact localA _
    intro b
    obtain ⟨q,hq⟩ := lift b
    obtain ⟨v',hv⟩ := run (step^[n] b)
    have start : R.act ((n+1) • g) b.val = R.act g (R.act (n • g) b.val) := by
      rw [succ_nsmul',R.mul]
    refine ⟨((q.map (R.act g).continuous).trans v').cast start
      (by rw [Function.iterate_succ_apply']),fun t => ?_⟩
    change i (((q.map (R.act g).continuous).trans v') t) = r t
    unfold r
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact (moves _ _).trans (congrArg (D.act (l g)) (hq _))
    · exact hv _

theorem compare {g v w : G} {z : Slice Z A h} {a : Path z y}
    {step next : ↥(i ⁻¹' {y}) → ↥(i ⁻¹' {y})}
    (tors : Principal i (action0 R)) (r : Runs i R g step a) (s : Runs i R v next a)
    (ker : l w = 0) (b c : ↥(i ⁻¹' {y})) (h0 : R.act v c.val = R.act w (R.act g b.val)) :
    (next c).val = R.act w (step b).val := by
  obtain ⟨q,hq⟩ := r b
  obtain ⟨p,hp⟩ := s c
  have eq : (fun t => R.act w (q t)) = fun t => p t := by
    apply tors.cover.eq_of_comp_eq (by fun_prop) p.continuous _ 0
    · rw [q.source,p.source,h0]
    · exact funext fun t => (tors.above ⟨w,ker⟩ (q t)).trans ((hq t).trans (hp t).symm)
  simpa only [Path.target] using (congrFun eq 1).symm

theorem periodic {p s : ℕ} {g : G} {step : ↥(i ⁻¹' {y}) → ↥(i ⁻¹' {y})}
    {z : Slice Z A h} {a : Path z y} (tors : Principal i (action0 R))
    (kill : ∀ w : l.ker, p • w = 0) (comm : ∀ w : l.ker, AddCommute (s • g) w.val)
    (run : Runs i R g step a) : ∀ b, step^[s*p^2] b = b := by
  refine drift R Subtype.val Subtype.val_injective ?_ kill g comm step ?_
  · intro b c
    have ib : i b.val = y := b.property
    have ic : i c.val = y := c.property
    obtain ⟨w,hw⟩ := tors.orbit b.val c.val (ib.trans ic.symm)
    exact ⟨w,hw.symm⟩
  · intro w b c eq
    refine compare tors run run (w := g+w.val-g) ?_ b c ?_
    · rw [map_sub,map_add,w.property,add_zero,sub_self]
    rw [eq,← R.mul,← R.mul,sub_add_cancel]

theorem advance {p s : ℕ} {g w : G} {step next : ↥(i ⁻¹' {y}) → ↥(i ⁻¹' {y})}
    {z z' : Slice Z A h} {a : Path z y} {a' : Path z' y}
    (tors : Principal i (action0 R)) (kill : ∀ v : l.ker, p • v = 0)
    (comm : ∀ v : l.ker, AddCommute (s • g) v.val)
    (ker : l w = 0) (cl : AddCommute g w) (run : Runs i R g step a)
    (r : Runs i R (p^2 • g) (step^[p^2]) a') (v : Runs i R (w + p^2 • g) next a') :
    ∀ b, (next^[s] b).val.val = deck W (s • w) b.val.val := by
  intro b
  have eq (n : ℕ) : (next^[n] b).val = R.act (n • w) (step^[p^2]^[n] b).val := by
    induction n with
    | zero => simp [zeroAct]
    | succ n ih =>
      rw [Function.iterate_succ_apply' next,Function.iterate_succ_apply' (step^[p^2])]
      refine compare tors r v (by simp [ker]) _ _ ?_
      rw [ih,← R.mul,← R.mul,succ_nsmul',add_assoc,(cl.nsmul_left _ |>.nsmul_right _).eq,add_assoc]
  have e := eq s
  rw [← Function.iterate_mul,mul_comm,periodic tors kill comm run b] at e
  exact (congrArg Subtype.val e).trans (pureDeck R _ (by simp [ker]) b.val)

set_option maxHeartbeats 900000 in
theorem revolve : Revolve_Stmt := by
  intro p s r d _ X E C _ _ _ _ _ x Z deg t T U α B H _ _ M N one up tp kill A h k F
    D R i tors above moves z g w G S y hy stable a inside Y Q b
  have run (c : Y) : ∃ d : Y, ∃ q : Path (R.act g c.val) d.val, ∀ t, i (q t) = a t := by
    have hc : i c.val = y := c.property
    have start : a.toContinuousMap 0 = i (R.act g c.val) := by
      rw [moves,hc]
      exact a.source
    let v := tors.cover.liftPath a.toContinuousMap _ start
    have pr (t) : i (v t) = a t := congrFun (tors.cover.liftPath_lifts _ _ start) t
    exact ⟨⟨v 1,(pr 1).trans a.target⟩,⟨v,tors.cover.liftPath_zero _ _ start,rfl⟩,pr⟩
  choose step runEq using run
  obtain ⟨a₀,ha₀,run₀⟩ := path moves g S hy stable a inside step runEq (p^2)
  have hg : G = w + p^2 • g := by
    unfold G motion
    rw [raise,mul_smul]
  have ker : H.l w = 0 := by
    have hc : H.l (central H z) = 0 := (H.e.symm (0,z)).property
    rw [show w = _ from rfl,map_nsmul,hc,smul_zero]
  let a' : Path (D.act (H.l G) y) y := a₀.cast (by rw [hg,map_add,ker,zero_add]) rfl
  have up' : U^N = 1 := by
    rw [show N = p^2*M by simpa only [mul_one] using raise p r 1,mul_comm,pow_mul,up,one_pow]
  have tp' : T^(N*s) = 1 := by
    rw [show N*s = p^2*(M*s) from raise p r s,mul_comm,pow_mul,tp,one_pow]
  obtain ⟨e,next,base,deckEq,run',aff⟩ :=
    RudolphSeamReturn.returning (s := s) (r := r+1) (d := d) H one up' tp' D R i
      tors.cover above moves z y a' b
  have runN : Runs i R (w + p^2 • g) next a₀ := by
    rw [← hg]
    exact run'
  have close := advance tors kill (commuted H one up tp d) ker ((shift H one up d z).nsmul_right _)
    (a := a) (step := step) runEq run₀ runN
  refine ⟨a',e,next,ha₀,base,deckEq,run',close,aff ⟨s*((p-1)/2),?_⟩⟩
  rw [mul_smul]
  exact close b

end
end Frontier.RudolphRevolve
