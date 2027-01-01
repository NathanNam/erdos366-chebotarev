import BD78Mask
import BD78Layer

namespace Erdos366.DoubleGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {a : Fin 3 → ℕ → W.Val R} {u₁ : W.Val (fun i => Board k (R i))}

def ringReading (W : World T) (t : ∀ i, R i) (u₁ : W.Val (fun i => Board k (R i)))
    (a : Fin 3 → ℕ → W.Val R) : W.Val R :=
  fun i r => rootR k (t i) (u₁ i r) (fun n => a 2 n i r)

def fieldReading (W : World T) (q : ∀ i, R i →+* F i) (l : Fin 3 → ℕ)
    (u₁ : W.Val (fun i => Board k (R i))) (a : Fin 3 → ℕ → W.Val R) : W.Val F :=
  fun i r => rootF k (q i) l (u₁ i r) (fun n => a 2 n i r)

/-- The subtraction uses the actual intermediate board restricted to B.
Only the masks of omitted products are needed at J. -/
theorem compare_root {z : W.Val R} {w : W.Val F}
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (branch tag B J)) (cap : Limits (branch tag B J) c k K D ε ρ)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i r, q i r = 0 ↔ t i ∣ r)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (hlen : ∀ l, (d l v:ℝ) = c l*K) (hx : Taps W tag c s K D a)
    (hy : Fragment W I B (cell k W a) u₁)
    (hr : Fragment W I J (ringReading W t u₁ a) z)
    (hf : Fragment W I J (fieldReading W q (fun b => d b v) u₁ a) w) :
    W.At (up (GateExpansion.bill h k K s)) (z - send W (injectTop q t k sur md last zero) w) := by
  refine transfer ho.1 hr (map_fragment ho.1 (injectTop q t k sur md last zero) hf) ?_
  let L := offTerms total (chooseThree (fun b => d b v)) k (cube k)
  have he : ringReading W t u₁ a -
      send W (injectTop q t k sur md last zero) (fieldReading W q (fun b => d b v) u₁ a) =
      (L.map (charged W t u₁ a)).sum := by
    funext i r
    rw [val_sum]
    exact carry_identity (sur i) (md i) (last i) (zero i)
      (fun b => d b v) (u₁ i r) (fun n => a 2 n i r)
  rw [he]
  refine mask_sum ho.1 _ _ fun p hp => cool_mask ho.1 (room hz hs ep eh ho cap hlen hp) ?_
  exact through_child ho t hx hy (List.mem_filter.mp hp).1

end
end Erdos366.DoubleGate
