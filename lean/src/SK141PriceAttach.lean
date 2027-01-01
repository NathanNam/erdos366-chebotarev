import SK141PriceLists

/-! Prices 6.19 with the arguments already realized. -/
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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {n : ℕ}

structure Stage (B : Batch L n) where
  C : ι → Type
  [fin : ∀ i, Finite (C i)]
  [ne : ∀ i, Nonempty (C i)]
  ctx : Ctx L C
  x : Args B C

attribute [instance] Stage.fin Stage.ne

variable {B : Batch L n}

def addReading (s : Stage B) {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (F : Raw L X) (y : ∀ i, s.C i → X i) : Stage B where
  C i := s.C i × F.Y i
  ctx := s.ctx.att F y
  x j i p := s.x j i p.1

/-- The remaining indices record occurrences, even when two probes coincide.
Inserting a supplied reading costs its actual increment. -/
inductive Schedule (B : Batch L n) :
    Stage B → Finset (Fin n) → Stage B → Asymptotic u → Prop where
  | done (s : Stage B) : Schedule B s ∅ s 0
  | take (s r : Stage B) (J : Finset (Fin n)) (j : Fin n) (d : Asymptotic u) :
      j ∈ J →
      Schedule B (addReading s (B.P j) (s.x j)) (J.erase j) r d →
      Schedule B s J r (s.ctx.inc (B.P j) (s.x j) + d)
  | insert (s r : Stage B) (J : Finset (Fin n)) (d : Asymptotic u)
      (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
      (I : Sector) (F : Raw L X) (y : ∀ i, s.C i → X i) :
      s.ctx.Typed I y → s.ctx.Supplies F y →
      Schedule B (addReading s F y) J r d →
      Schedule B s J r (s.ctx.inc F y + d)

/-- Prices 4623–4632. Include existence, so universal comparison of
procedures does not pass by excluding all complete executions. -/
def p6_19 : Prop :=
  ∀ (ι : Type) (u : Ultrafilter ι), sourceLimit u → ∀ (L : Series u) (n : ℕ) (B : Batch L n)
    (s : Stage B), ok s.ctx B s.x →
    (∃ r d, Schedule B s Finset.univ r d) ∧
    0 ≤ charge s.ctx B s.x ∧
    (supplied s.ctx B s.x 0 → charge s.ctx B s.x = 0) ∧
    ∀ r d, Schedule B s Finset.univ r d →
      supplied r.ctx B r.x 0 ∧ d = charge s.ctx B s.x

end
end Erdos366.Register.Supply
