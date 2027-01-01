import BB78Mask
import BB78Share


namespace Erdos366.GateHeat
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry

variable {B J C I : Sector} {a b s t H : ℝ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {D E : α → Type}
  {x : W.Val D} {y : W.Val E} {z : W.Val G}

theorem cool_mask (j : J ≤ I) {v : ℝ} (h : H ≤ v) (m : Masked W I J v z) :
    Masked W I J H z := by
  obtain ⟨c,k⟩ := m
  exact ⟨c,k.mono (Probe.mask_mono j (fun _ _ => by simpa only [temp_up] using h))⟩

theorem transparent (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (f : ∀ i, D i → E i → G i) (tx : W.Typed B x) (ty : W.Typed C y)
    (hx : W.At (up a) x) (hy : W.At (up b) y)
    (h : (∀ d : ℝ, W.At (up d) x) ∨ (∀ d : ℝ, W.At (up d) y)) (v : ℝ) :
    Masked W I J v (fun i w => f i (x i w) (y i w)) := by
  rcases h with h|h
  · obtain ⟨a',u⟩ := lift_left g b v
    exact cool_mask j u (mask_product g l r j f tx ty (h a') hy)
  · obtain ⟨b',u⟩ := lift_left (show Between C J B from Or.symm g) a v
    rw [← heat_flip g] at u
    exact cool_mask j u (mask_product g l r j f tx ty hx (h b'))

variable [∀ i, Finite (D i)] [∀ i, Finite (E i)]
  [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (E i)]

/-- Prices Lemma 6.10. Both orders, arbitrary real input temperatures and
any ambient interval. The middle conclusion quantifies over all fragments. -/
theorem lemma_6_10 (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (f : ∀ i, D i →+ E i →+ G i)
    (hx : W.Has (Probe.tap (up a) : Probe T B D) x)
    (hy : W.Has (Probe.tap (up b) : Probe T C E) y) :
    let v : W.Val G := fun i w => f i (x i w) (y i w)
    IsLeast {u | ∃ s t, Equilibrium B J C s t ∧ s*a + t*b = u} (heat B J C a b) ∧
    (∀ z, Fragment W I J v z → W.Has (Probe.tap (up (heat B J C a b)) : Probe T J G) z) ∧
    (((∀ d : ℝ, W.At (up d) x) ∨ (∀ d : ℝ, W.At (up d) y)) →
      ∀ H : ℝ, Masked W I J H v) := by
  obtain ⟨tx,fx⟩ := World.has_tap.mp hx
  obtain ⟨ty,fy⟩ := World.has_tap.mp hy
  let F : ∀ i, D i → E i → G i := fun i a b => f i a b
  exact ⟨heat_min g a b,fun z hz => World.has_tap.mpr
    ⟨hz.1,fragment_heat j (mask_product g l r j F tx ty fx fy) hz⟩,
    transparent g l r j F tx ty fx fy⟩

end
end Erdos366.GateHeat
