import SK141PriceLists

/-! Prices 6.24 for the full mixed list. Prices 6.25 for the two children
of a convolution gate with ordinary realizations and the floor-zero mask. -/
namespace Erdos366.Register.Supply
noncomputable section
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus (Series)
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- Prices 4797–4802. Each x or y already includes its own homomorphic
image. No independence between the components of either list. -/
def p6_24 : Prop :=
  ∀ (ι : Type) (u : Ultrafilter ι), sourceLimit u → ∀ (L : Series u) (n : ℕ) (B : Batch L n)
    (C D : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] (Γ : Ctx L C) (Δ : Ctx L D)
    (x : Args B C) (y : Args B D), ok Γ B x → ok Δ B y →
    charge Γ B x ≤ charge (Γ.prod Δ) B (fun j i p => x j i p.1 + y j i p.2)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y Z : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
  {C D : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
  [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]

def child (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop :=
  Γ.Typed I x ∧ Γ.At 0 x

def between (I K J A : Sector) : Prop :=
  I ≤ A ∧ K ≤ A ∧ J ≤ A ∧
  ((I.hi < J.lo ∧ J.hi < K.lo) ∨ (K.hi < J.lo ∧ J.hi < I.lo))

/-- The transfer premise ranges over every ordinary context. It does
not assume that the two input values come from independent factors. -/
def propagate (I K J A : Sector) (h : ℝ) (g : ∀ i, X i →+ Y i →+ Z i) (L : Series u) : Prop :=
  ∀ (E : ι → Type) [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
    (Γ : Ctx L E) (x : ∀ i, E i → X i) (y : ∀ i, E i → Y i),
    child Γ I x → child Γ K y → Γ.At (fun _ => up (3*h)) y →
      Γ.Supplies (Probe.mask J 0 (up h) : Probe L A Z).rep
        (fun i p => g i (x i p) (y i p))

def rawDeficit (Γ : Ctx L C) (Δ : Ctx L D) (J A : Sector) (h : ℝ)
    (g : ∀ i, X i →+ Y i →+ Z i) (x : ∀ i, C i → X i) (y : ∀ i, D i → Y i) :
    Asymptotic u :=
  (Probe.tap (up h) : Probe L J Z).cap 0 -
    (Γ.prod Δ).inc (Probe.mask J 0 (up h) : Probe L A Z).rep
      (fun i p => g i (x i p.1) (y i p.2))

/-- Prices 4839–4859. In Spectral 9462–9476, Fy is the 3h tap and
Fz the h tap on the middle fragment. Read Fz via its ambient mask.
The comparator w can have any independent context with the floor tap. -/
def p6_25 : Prop :=
  ∀ (ι : Type) (u : Ultrafilter ι), sourceLimit u → ∀ (L : Series u)
    (X Y Z : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    (g : ∀ i, X i →+ Y i →+ Z i)
    (I K J A : Sector) (h : ℝ), 0 < h → between I K J A → propagate I K J A h g L →
    ∀ (C D E : ι → Type)
      [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
      (Γ : Ctx L C) (Δ : Ctx L D) (Θ : Ctx L E)
      (x : ∀ i, C i → X i) (y : ∀ i, D i → Y i) (w : ∀ i, E i → Y i),
      child Γ I x → child Δ K y → child Θ K w →
        let F := (Probe.tap (up (3*h)) : Probe L K Y)
        rawDeficit Γ Δ J A h g x y ≤
          F.cap 0 - Δ.inc F.rep y + rawDeficit Γ Θ J A h g x w

end
end Erdos366.Register.Supply
