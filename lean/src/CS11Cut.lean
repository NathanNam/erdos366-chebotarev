import CS11Account
namespace Erdos366.TwoCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm
variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I U J K : Sector} {H S Y : ℝ} {x : X → Vec ι}

def toll (k : ℕ) (H S : ℝ) := (k:ℝ) * (H * S * Real.exp (-S))

variable {r : ℕ} {P : Plane} {d e : ℝ} {b : Family X}

omit [Fintype X] [Nonempty X] in
theorem site_bound (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : Sites Y S H r I U K P d) :
    (K.w {0,P} - K.dot 0) * Real.log (Fintype.card (Box ι r)) ≤
      toll (Fintype.card ι) H S := by
  have w := a.2.2.2.2.2
  rw [Finset.singleton_union,Sector.w_singleton] at w
  simp only [Box,Fintype.card_fun,ZMod.card,Nat.cast_pow,Real.log_pow]
  unfold toll
  rw [mul_left_comm, mul_comm (K.w _ - _)]
  exact mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)

omit [Nonempty X] in
/-- Both fresh coordinates are kept. Only the discarded residue has a
nonvertical site. Its cost is charged on the full assignment. -/
theorem cut_account (old : Account A b e) (tx : A.Typed I x)
    (h : I.Bisect U K) (a : Sites Y S H r I U K P d) :
    Account (arena A U K (Box ι r)) (fun L => cut (b L) x r d P H 1)
      (e + toll (Fintype.card ι) H S) := by
  have pr : (arena A U K (Box ι r)).Local A Prod.fst := Env.local_fst
  have z := old.pull pr
  have c := (z.floor (fun w => w.2.1)).floor (fun w => w.2.2)
  have y := c.scalar (diff_type h (tx.post (reduce r))) d
  have s := y.sloped (z_type A U K ι r) (site_bound ι a)
  have fin := s.scalar (Carry.typed x h.left_le (old_type x tx r) (y_type A U K ι r)) H
  simp only [cut,attach,Splice.base,pair,one_mul,one_smul,comap_add,comap_tap,← add_assoc]
  exact fin

variable {p : Erdos366.CascadeGate.Plan}

omit [Nonempty X] in
/-- The second cut reads precisely the retained value of the first.
The two site inequalities are the ones built into the given plan. -/
theorem pair_account (old : Account A b e) (tx : A.Typed I x)
    (hp : Erdos366.CascadeGate.Ready p I J Y S H) :
    Account (env p A J ι) (fun L => attachPair p (b L) x H 1)
      (e + 2 * toll (Fintype.card ι) H S) := by
  have u := cut_account old tx hp.1 hp.2.2.1
  have t := (y_type A p.mid p.drop₁ ι p.r).post liftBox
  rw [show e + 2 * toll (Fintype.card ι) H S =
    e + toll (Fintype.card ι) H S + toll (Fintype.card ι) H S by ring]
  exact cut_account u t hp.2.1 hp.2.2.2

omit [Nonempty X] in
theorem cut_floor {L : PriceModel} {a : Body L X}
    (z : Holds a (tap L 0 id)) (x : X → Vec ι) (r : ℕ) (d : ℝ) (P : Plane) (H : ℝ) :
    Holds (cut a x r d P H 1) (tap L 0 id) := by
  have p := z.comap (Prod.fst : X × Fresh ι r → X)
  rw [Body.comap_tap,Function.id_comp] at p
  have z₁ := parts a (Box ι r)
  have e : Holds (Splice.base a (Box ι r)) (tap L 0 id) := by
    change Holds _ (tap L 0 (fun w : X × Fresh ι r => (w.1,(w.2.1,w.2.2))))
    rw [tap_pair,tap_pair]
    exact (p.right _).add (z₁.1.add z₁.2)
  exact ((e.right _).right _).right _

omit [Nonempty X] in
theorem pair_floor {L : PriceModel} {a : Body L X}
    (z : Holds a (tap L 0 id)) (p : Erdos366.CascadeGate.Plan)
    (x : X → Vec ι) (H : ℝ) :
    Holds (attachPair p a x H 1) (tap L 0 id) :=
  cut_floor (cut_floor z x p.r p.d₁ p.p₁ H) keep p.q p.d₂ p.p₂ H

end
end Erdos366.TwoCuts
