import BG79Step

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q R : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T R}
    {X Y G : α → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : ∀ i, P i → X i} {y : ∀ i, Q i → Y i} {w : ∀ i, R i → Y i}
    {I B J C : Sector} {a h : ℝ}
open Erdos366.QuotientTerm (Fragment)
variable {W : World T} {v z : W.Val G}

theorem restore {p : Plane} (j : J ≤ I)
    (hx : W.Has (Probe.tap p : Probe T I G) v) (m : Masked W I J h v) :
    W.Has (Probe.mask J p (up h) : Probe T I G) v := by
  obtain ⟨c,hc⟩ := m
  apply (World.has_sup.mpr ⟨hc,hx⟩).mono
  apply Probe.le_of_res j
  · rw [Probe.res_sup _ _ j,Probe.res_mask _ _ j,Probe.res_mask _ _ j]
    exact le_sup_left
  · intro K k hk
    rw [Probe.res_sup _ _ k,Probe.res_mask_apart _ _ j k hk,Probe.res_tap _ k]
    exact le_sup_right

theorem raise (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (m : ∀ i, X i →+ Y i →+ G i) (hh : 0 ≤ h)
    (share : ∀ s t, Equilibrium B J C s t → 1/3 ≤ t) :
    Propagates (T := T) (C := C) B 0 m (Probe.tap (up (3*h))) (Probe.mask (I := I) J 0 (up h)) := by
  intro W x y hx hy e
  obtain ⟨tx,x0⟩ := World.has_tap.mp hx
  obtain ⟨ty,y0⟩ := World.has_tap.mp hy
  let f := fun i u v => m i u v
  have x' : W.At (up 0) x := by rw [up_zero]; exact x0
  have heatBound : h ≤ heat B J C 0 (3*h) := by
    obtain ⟨s,t,o,eq⟩ := (certify g 0 (3*h)).1
    rw [← eq]
    nlinarith [share s t o]
  have z0 : W.Has (Probe.tap 0 : Probe T I G) (fun i p => m i (x i p) (y i p)) :=
    World.has_tap.mpr ⟨(tx.mono l).map₂ (ty.mono r) f,x0.map₂ y0 f⟩
  exact restore j z0 (cool_mask j heatBound (mask_product g l r j f tx ty x' (World.has_tap.mp e).2))

end
end Erdos366.ReplaceGate
