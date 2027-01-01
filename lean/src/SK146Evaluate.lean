import SK141PriceGates

/-! Prices 6.7 and 6.15 at the countable ordered limit.
All term sectors, expression sizes and attachment counts are fixed. -/
namespace Erdos366.Register.Supply
noncomputable section
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus (Series)
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7900

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {C D X : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
  [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

def temperedAt (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop :=
  Γ.Typed I x ∧ ∃ a : ℝ, Γ.At (fun _ => up a) x

def boundedAt (I : Sector) (F : Raw L X) : Prop :=
  ∃ a b : ℝ, Probe.tap (up a) ≤ Probe.mk I F ∧ Probe.mk I F ≤ Probe.tap (up b)

/-- One fragment, simultaneously for every fixed real h. The off-sector
constant may be chosen after h, as in Prices 4261. -/
def isFragment (Γ : Ctx L C) (I J : Sector) (x y : ∀ i, C i → X i) : Prop :=
  J ≤ I ∧ temperedAt Γ I x ∧ temperedAt Γ J y ∧
    ∀ h : ℝ, ∃ a : ℝ, Γ.Supplies (Probe.mask J (up a) (up h) : Probe L I X).rep (x-y)

/-- Equivalence in Prices 3068–3070 requires mutual supply upon attachment. -/
def mutualReading (Γ : Ctx L C) (F G : Raw L X) (x y : ∀ i, C i → X i) : Prop :=
  (Γ.att F x).Supplies G (fun i z => y i z.1) ∧
  (Γ.att G y).Supplies F (fun i z => x i z.1)

/-- The same context can have any number of extensions. The splice in
part (iii) uses F on J and the given point a everywhere else. -/
def p6_7 : Prop :=
  ∀ (κ : Type) (v : Ultrafilter κ), sourceLimit v → ∀ (A : Series v)
    (B X : κ → Type) [∀ i, Finite (B i)] [∀ i, Nonempty (B i)]
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (Γ : Ctx A B) (I J : Sector) (x : ∀ i, B i → X i), temperedAt Γ I x → J ≤ I →
    (∃ R : Raw A X, Γ.Supplies R x ∧
      ∃ y, isFragment (Γ.att R x) I J (fun i z => x i z.1) y) ∧
    ∀ (D : κ → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx A D) (π : ∀ i, D i → B i), Γ.Ext Δ π →
      let x' := fun i d => x i (π i d)
      ∀ y, isFragment Δ I J x' y →
        (∀ p : Plane, Δ.At (fun _ => p) x' → Δ.At (fun _ => p) y) ∧
        ∀ a : Plane, Γ.At (fun _ => a) x →
          ∀ F : Raw A X, boundedAt J F →
            mutualReading Δ ((Probe.mk J F).focus I a).rep F x' y

/-- One variable group along the index set. It may grow without bound. -/
structure LetterGroup (κ : Type) where
  X : κ → Type
  [fin : ∀ i, Finite (X i)]
  [grp : ∀ i, AddCommGroup (X i)]

attribute [instance] LetterGroup.fin LetterGroup.grp

/-- Prices 4450–4459. A term has one output. The map constructor applies
a homomorphism to a finite tuple of terms of a common sector. -/
inductive Expr (Γ : Ctx L C) : LetterGroup ι → Sector → Type 1 where
  | leaf {X : LetterGroup ι} {I : Sector} (x : ∀ i, C i → X.X i)
      (h : temperedAt Γ I x) : Expr Γ X I
  | map {n : ℕ} {Xs : Fin n → LetterGroup ι} {Y : LetterGroup ι} {I : Sector}
      (t : ∀ j, Expr Γ (Xs j) I)
      (f : ∀ i, (∀ j, (Xs j).X i) →+ Y.X i) : Expr Γ Y I
  | widen {X : LetterGroup ι} {I J : Sector} (t : Expr Γ X I) (h : I ≤ J) : Expr Γ X J
  | gate {X Y Z : LetterGroup ι} {I K J A : Sector}
      (l : Expr Γ X I) (r : Expr Γ Y K) (b : between I K J A)
      (g : ∀ i, X.X i →+ Y.X i →+ Z.X i) : Expr Γ Z J

/-- Actual values throughout an expression. The extension map π carries
the original arguments, while gate outputs use fragments in Δ. -/
inductive Realizes (Γ : Ctx L C) (Δ : Ctx L D) (π : ∀ i, D i → C i) :
    {X : LetterGroup ι} → {I : Sector} → Expr Γ X I → (∀ i, D i → X.X i) → Prop where
  | leaf {X : LetterGroup ι} {I : Sector} (x : ∀ i, C i → X.X i) (h : temperedAt Γ I x) :
      Realizes Γ Δ π (.leaf (X := X) x h) (fun i d => x i (π i d))
  | map {n : ℕ} {Xs : Fin n → LetterGroup ι} {Y : LetterGroup ι} {I : Sector}
      {t : ∀ j, Expr Γ (Xs j) I} (f : ∀ i, (∀ j, (Xs j).X i) →+ Y.X i)
      {x : ∀ j i, D i → (Xs j).X i} (h : ∀ j, Realizes Γ Δ π (t j) (x j))
      (ht : temperedAt Δ I (fun i d => f i (fun j => x j i d))) :
      Realizes Γ Δ π (.map (Y := Y) t f) (fun i d => f i (fun j => x j i d))
  | widen {X : LetterGroup ι} {I J : Sector} {t : Expr Γ X I} {x : ∀ i, D i → X.X i}
      (b : I ≤ J) (h : Realizes Γ Δ π t x) (ht : temperedAt Δ J x) :
      Realizes Γ Δ π (.widen t b) x
  | gate {X Y Z : LetterGroup ι} {I K J A : Sector}
      {l : Expr Γ X I} {r : Expr Γ Y K} (b : between I K J A)
      (g : ∀ i, X.X i →+ Y.X i →+ Z.X i)
      {x : ∀ i, D i → X.X i} {y : ∀ i, D i → Y.X i} {z : ∀ i, D i → Z.X i}
      (hx : Realizes Γ Δ π l x) (hy : Realizes Γ Δ π r y)
      (hz : isFragment Δ A J (fun i d => g i (x i d) (y i d)) z) :
      Realizes Γ Δ π (.gate (Z := Z) l r b g) z

/-- The empty sequence includes a realization present in the original context.
Each subsequent step attaches one supplied ordinary reading. -/
inductive EvalPath (Γ : Ctx L C) :
    {D : ι → Type} → [∀ i, Finite (D i)] → [∀ i, Nonempty (D i)] →
      Ctx L D → (∀ i, D i → C i) → Prop where
  | here : EvalPath Γ Γ (fun _ => id)
  | step {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      {Δ : Ctx L D} {π : ∀ i, D i → C i} (h : EvalPath Γ Δ π)
      {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
      (I : Sector) (F : Raw L Y) (x : ∀ i, D i → Y i)
      (ht : Δ.Typed I x) (hs : Δ.Supplies F x) :
      EvalPath Γ (Δ.att F x) (fun i p => π i p.1)

/-- A given successful evaluation suffices for all extensions and realizations.
The conclusion quantifies over arbitrary extensions, not just evaluation paths. -/
def p6_15 : Prop :=
  ∀ (κ : Type) (v : Ultrafilter κ), sourceLimit v → ∀ (A : Series v)
    (B : κ → Type) [∀ i, Finite (B i)] [∀ i, Nonempty (B i)]
    (Γ : Ctx A B) (X : LetterGroup κ) (I : Sector) (t : Expr Γ X I)
    (F : Raw A X.X), boundedAt I F →
    (∃ (D : κ → Type) (_ : ∀ i, Finite (D i)) (_ : ∀ i, Nonempty (D i))
       (Δ : Ctx A D) (π : ∀ i, D i → B i) (y : ∀ i, D i → X.X i),
       EvalPath Γ Δ π ∧ Realizes Γ Δ π t y ∧ Δ.Supplies F y) →
    ∀ (D : κ → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx A D) (π : ∀ i, D i → B i), Γ.Ext Δ π →
      ∀ y, Realizes Γ Δ π t y → Δ.Supplies F y

end
end Erdos366.Register.Supply
