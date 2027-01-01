import BF79Context

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.GateExpansion
open Erdos366.BaseChange
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {l : ∀ i, Q i → P i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h : ℝ}

def screen (T : Series u) (I J : Sector) (G : α → Type)
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] (h : ℝ) : Raw T G :=
  raw (Probe.mask J 0 (up h) : Probe T I G)

theorem equivalent (j : J ≤ I) (hx : Floor Γ I x) (hy : Follows Γ I J x y) (h : ℝ) :
    Γ.Supplies (screen T I J G h) x ↔ Γ.Supplies (Raw.tap (fun _ => up h)) y := by
  have f := hy.2 Γ.ext_refl
  have v : (canonical Γ).Has (Probe.mask J 0 (up h) : Probe T I G) (port Γ x - port Γ y) :=
    (at_height j (floor_has hx) f h).2
  have t := (World.has_tap.mp (floor_has hy.1)).1
  unfold screen
  rw [← realize hx.1,Ctx.supplies_tap,← reflect_tap]
  constructor
  · intro e
    have q := e.sub v
    rw [sub_sub_cancel] at q
    exact Erdos366.Nested.on_piece j t q
  · intro e
    have yy : (canonical Γ).Has (Probe.mask J 0 (up h) : Probe T I G) (port Γ y) := by
      have q : (canonical Γ).Has ((Probe.mask J 0 (up h) : Probe T I G).res J) (port Γ y) := by
        rw [Probe.res_mask _ _ j]
        exact World.has_tap.mpr ⟨t,e⟩
      exact ((World.has_res j).mp q).2
    simpa only [sub_add_cancel] using v.add yy

theorem exchange (j : J ≤ I) (hx : Floor Γ I x) (hy : Follows Γ I J x y) (h : ℝ) :
    Γ.inc (screen T I J G h) x = Γ.inc (Raw.tap (fun _ => up h)) y := by
  let A := screen T I J G h
  let B : Raw T G := Raw.tap (fun _ => up h)
  have a := Γ.att_ext A x
  have b := Γ.att_ext B y
  have s := ((equivalent j (floor_pull hx a) (follows_pull hy a) h).mp
    (Γ.supplies_att A x)).inc
  have t := ((equivalent j (floor_pull hx b) (follows_pull hy b) h).mpr
    (Γ.supplies_att B y)).inc
  exact (add_zero _).symm.trans ((congrArg (_ + ·) s.symm).trans
    ((Γ.inc_swap A B x y).trans ((congrArg (_ + ·) t).trans (add_zero _))))

end
end Erdos366.FreshGate
