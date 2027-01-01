import CC77Band
import CC77Price
namespace Erdos366.RegisterGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate
open Erdos366.MarkerGate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.BaseChange Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof Erdos366.ShadowHeight
open Erdos366.TapPrice Erdos366.Projection Erdos366.ImageGate Erdos366.SameGate
open Erdos366.DigitMotion (letters)
open Erdos366.BillGate Erdos366.UnderMarkers
open scoped Classical
set_option maxRecDepth 7500
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.ReplaceGate (Held)
open Erdos366.FreshGate (raw)

variable {β : Type}

/-- A marker on a single leaf. Both the index and the height can
vary among positions in a list. -/
structure Entry (β E : Type) [Field E] [NumberField E] where
  leaf : β
  aut : E ≃ₐ[ℚ] E
  lo : ℝ
  hi : ℝ
  height : ℝ
  pos : 0 < lo
  order : lo ≤ hi
  floor : 0 ≤ height

def scalarCost (tag : β → Sector) (ε : ℝ) (r : Entry β E) :=
  (tag r.leaf).mass * r.height * (Real.log (r.hi / r.lo) + 2*ε)

/-- Full capacity with multiplicity. No grouping by automorphism. -/
def capacity (d : ℕ) (tag : β → Sector) (ε : ℝ) (R : List (Entry β E)) :=
  (R.map (fun r => (d:ℝ) * scalarCost tag ε r)).sum

def expand (d : ℕ) (R : List (Entry β E)) :=
  R.flatMap (fun r => (List.finRange d).map (Prod.mk r))

omit [IsGalois ℚ E] in
theorem sum_expand (d : ℕ) (tag : β → Sector) (ε : ℝ) (R : List (Entry β E)) :
    ((expand d R).map (fun z => scalarCost tag ε z.1)).sum = capacity d tag ε R := by
  induction R with
  | nil => rfl
  | cons r R h =>
    unfold expand capacity at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,h,List.map_cons,List.sum_cons,
      List.map_map]
    congr 1
    change ((List.finRange d).map (fun _ => scalarCost tag ε r)).sum = _
    rw [List.map_const',List.sum_replicate,List.length_finRange,nsmul_eq_mul]

def windowAt (Z : ScaledModel v κ) (tag : β → Sector) (c : β → ℝ) (ε : ℝ)
    (z : Entry β E × Fin d) : Probe Z.series (tag z.1.leaf) Z.R :=
  Z.win (tag z.1.leaf) .id 0
    (rise 0 z.1.height (physical (c z.1.leaf) z.1.lo z.1.hi ε))

def readRaw (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime])
    (A : β → Set (Fin d → 𝓞 E)) (z : Entry β E × Fin d) (i : Z.ι)
    (x : ∀ l, ↥(A l)) :=
  Z.sec (branchOf (v := v) ι z.1.aut ((x z.1.leaf).val z.2)) i

def requests (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime])
    (A : β → Set (Fin d → 𝓞 E)) (tag : β → Sector) (c : β → ℝ) (ε : ℝ)
    (R : List (Entry β E)) :=
  (expand d R).map (ticket (I := fun z => tag z.1.leaf) (windowAt Z tag c ε) (readRaw Z ι A))

def deductions (Z : ScaledModel v κ) (d : ℕ) (tag : β → Sector) (c : β → ℝ) (ε : ℝ)
    (R : List (Entry β E)) :=
  seedsOf (I := fun z => tag z.1.leaf) (windowAt Z tag c ε) (expand d R)

def Loaded (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime])
    (A : β → Set (Fin d → 𝓞 E)) (tag : β → Sector) (c : β → ℝ) (ε : ℝ)
    (R : List (Entry β E)) {P : Z.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (Γ : Ctx Z.series P) (j : ∀ i, P i → ∀ l, ↥(A l)) :=
  ∀ r ∈ R, ∀ k : Fin d, Γ.Supplies (raw (windowAt Z tag c ε (r,k)))
    (fun i z => readRaw Z ι A (r,k) i (j i z))

/-- The same register can support many requests. Each selected leaf
must have a single entry that covers the entire requested band. -/
def Supports (R : List (Entry β E)) (σ : E ≃ₐ[ℚ] E) (w : β → ℕ) (a b U : ℝ) :=
  (∀ l, w l ≤ 1) ∧ ∀ l, 0 < w l → ∃ r ∈ R,
    r.leaf = l ∧ r.aut = σ ∧ Icc a b ⊆ Icc r.lo r.hi ∧ U ≤ r.height

end
end Erdos366.RegisterGate
