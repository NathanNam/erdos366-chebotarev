import SK141PriceAttach
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeDefect

/-! Prices 4.12, 4.13, 4.16, 4.22 and the ordered versions needed for
the prefix exchange in 5.11. These are proposition definitions. -/
namespace Erdos366.Register.Supply
noncomputable section
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus (Series)
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7600

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)

/-- One probe on the sum of two typed values in separate contexts. -/
def separateAt : Prop :=
  ∀ (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (I : Sector) (G : Raw L X)
    (C D : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Γ : Ctx L C) (Δ : Ctx L D) (f : ∀ i, C i → X i) (y : ∀ i, D i → X i),
    Γ.Typed I f → Δ.Typed I y →
    Γ.inc G f ≤ (Γ.prod Δ).inc G (fun i p => f i p.1 + y i p.2)

/-- The displayed maximum is split into an attained value and a universal bound.
The first argument of defect is the extra probe. -/
def maximumAt : Prop :=
  ∀ (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (I : Sector) (F G : Raw L X),
    let d := (Probe.mk I G).defect (Probe.mk I F)
    (F.port I).Typed I (fun _ => Prod.fst) ∧
    (F.port I).Supplies F (fun _ => Prod.fst) ∧
    (F.port I).inc G (fun _ => Prod.fst) = d ∧
    ∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      (Γ : Ctx L C) (f : ∀ i, C i → X i),
      Γ.Typed I f → Γ.Supplies F f → Γ.inc G f ≤ d

/-- Characterize order by both the defect and ordinary supply. -/
def orderedAt : Prop :=
  ∀ (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (I : Sector) (F G : Raw L X),
    let P := Probe.mk I F
    let Q := Probe.mk I G
    (Q.defect P = 0 ↔ Q ≤ P) ∧
    (Q ≤ P ↔ ∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      (Γ : Ctx L C) (f : ∀ i, C i → X i),
      Γ.Typed I f → Γ.Supplies F f → Γ.Supplies G f) ∧
    (Q < P → Q.len < P.len) ∧
    (∀ R : Probe L I X, P ⊔ Q ≤ R ↔ P ≤ R ∧ Q ≤ R)

/-- Meet via a witness in the saturated world, not necessarily in the
original context. Record the binary laws needed to iterate the meet. -/
def latticeAt : Prop :=
  ∀ (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (I : Sector) (P Q : Probe L I X),
    (∀ (W : World L) (x : W.Val X),
      W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y)) ∧
    (∀ R : Probe L I X, R ≤ P ⊓ Q ↔ R ≤ P ∧ R ≤ Q) ∧
    (∀ R : Probe L I X, P ≤ R → P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R) ∧
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len

/-- A single ordinary index. No sequence-limit assertion uses this index. -/
abbrev Point := Series (pure () : Ultrafilter Unit)

def p4_12 : Prop := ∀ A : Point, separateAt A

def p4_13 : Prop := ∀ A : Point, maximumAt A

def p4_16 : Prop := ∀ A : Point, orderedAt A

def p4_22 : Prop := ∀ A : Point, latticeAt A

/-- Subtracting two supplied values is used at Spectral 13424. -/
def subtractionAt : Prop :=
  ∀ (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (I : Sector) (P : Raw L X)
    (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Ctx L C) (x z : ∀ i, C i → X i),
    Γ.Typed I x → Γ.Typed I z →
    Γ.Supplies P (fun i c => x i c + z i c) → Γ.Supplies P x → Γ.Supplies P z

variable {L} {n : ℕ}

/-- Keep the same tuple group, assignment and sector at each position.
The intermediate batch is B itself. -/
structure PrefixSpan (B : Batch L n) where
  base : ∀ j, Raw L (B.X j)
  last : ∀ j, Raw L (B.X j)
  bounded : ∀ j, ∃ a b : ℝ,
    Probe.tap (up a) ≤ Probe.mk (B.I j) (base j) ∧ Probe.mk (B.I j) (last j) ≤ Probe.tap (up b)
  between : ∀ j, Probe.mk (B.I j) (base j) ≤ Probe.mk (B.I j) (B.P j) ∧
    Probe.mk (B.I j) (B.P j) ≤ Probe.mk (B.I j) (last j)

def extendedBatch (B : Batch L n) (r : PrefixSpan B) : Batch L n where
  X := B.X
  I := B.I
  P := r.last
  bounded := fun j => (r.bounded j).imp fun _ h =>
    h.imp fun _ k => ⟨k.1.trans ((r.between j).1.trans (r.between j).2), k.2⟩

def extraLength (B : Batch L n) (r : PrefixSpan B) (P : ∀ j, Raw L (B.X j)) :
    Asymptotic u :=
  ∑ j, ((P j).len (B.I j) - (r.base j).len (B.I j))

/-- Unnormalized C1:shortfall. No product or independence assumption on
the tuple values. Both charges include exactly one subtraction per seed. -/
def completionAt (A : Series u) : Prop :=
  ∀ (m : ℕ) (B : Batch A m) (r : PrefixSpan B)
    (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Ctx A C) (x : Args B C), ok Γ B x →
    (∀ j, Γ.Supplies (r.base j) (x j)) →
    let q := extraLength B r B.P - charge Γ B x
    let f := extraLength B r r.last - charge Γ (extendedBatch B r) x
    0 ≤ q ∧ q ≤ f

/-- Ordered-space instances only, with the list consequence for this exchange. -/
def p5_11 : Prop :=
  ∀ (κ : Type) (v : Ultrafilter κ), sourceLimit v →
    ∀ A : Series v, separateAt A ∧ maximumAt A ∧ orderedAt A ∧ latticeAt A ∧
      subtractionAt A ∧ completionAt A

end
end Erdos366.Register.Supply
