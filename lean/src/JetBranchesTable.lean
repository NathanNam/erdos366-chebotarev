import JetWalk
import JetBranches

/-! Identify both tables with the existing base and extension walks.
The base minimum exists along every schedule starting with a finitely
generated kernel. The flattened extension uses the grouped minima. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

section Base
variable (B : Rows F ι m)

def baseTable : Table F F.A ι m where
  up := RingHom.id _
  slot := B.slot
  pt := B.pt
  restrict := fun _ _ => rfl
  row := B.row
  den := B.den
  hn := B.hn

theorem baseTable_values (k : ι → ℕ) (i : ι) :
    (baseTable B).values k i = B.values k i := rfl

variable [DecidableEq ι]

theorem baseTable_cost (k : ι → ℕ) (L : List ι) :
    (baseTable B).cost k L = B.cost k L := by
  induction L generalizing k with
  | nil => rfl
  | cons i L ih =>
    rw [Table.cost,Rows.cost,ih]
    rfl

variable [Fintype ι]

theorem baseTable_attained (hb : B.Independent) (k : ι → ℕ) (hk : (B.ker k).FG)
    (L : List ι) : (baseTable B).Attained k L := by
  induction L generalizing k with
  | nil => exact True.intro
  | cons i L ih =>
    obtain ⟨z,_,hz,_⟩ := B.image hb hk i
    rw [Table.Attained,baseTable_values,hz.csInf_eq]
    exact ⟨hz,ih _ (B.fg_next hk i)⟩

theorem baseTable_start (hb : B.Independent) (L : List ι) : (baseTable B).Attained 0 L :=
  baseTable_attained B hb 0 (by rw [B.ker_zero]; exact Module.Finite.fg_top) L

end Base

variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)

def branchTable : Table F S (ι × Fin e) m where
  up := H.up
  slot r := B.slot r.1
  pt r := H.branch (B.slot r.1) r.2
  restrict r := H.restrict (B.slot r.1) r.2
  row r := C.row r.1 r.2
  den r := C.den r.1 r.2
  hn r := C.hn r.1 r.2

theorem branchTable_values (k : ι × Fin e → ℕ) (r : ι × Fin e) :
    (branchTable C).values k r = flatValues C k r := rfl

variable [DecidableEq ι]

theorem branchTable_cost (k : ι × Fin e → ℕ) (L : List (ι × Fin e)) :
    (branchTable C).cost k L = flatCost C k L := by
  induction L generalizing k with
  | nil => rfl
  | cons r L ih =>
    rw [Table.cost,flatCost,ih]
    rfl

theorem branchTable_attained (k : ι × Fin e → ℕ) (L : List (ι × Fin e)) :
    (branchTable C).Attained k L ↔ FlatAttained C k L := by
  induction L generalizing k with
  | nil => rfl
  | cons r L ih =>
    rw [Table.Attained,FlatAttained,ih]
    rfl

theorem branchTable_walk (k : ι → ℕ) (L : List ι) (h : C.Attained k L) :
    (branchTable C).cost (fun r => k r.1) (flatList e L) = C.cost k L ∧
      (branchTable C).Attained (fun r => k r.1) (flatList e L) := by
  rw [branchTable_cost,branchTable_attained]
  exact flat_walk C k L h

end
end Global366.Jet
#print axioms Global366.Jet.baseTable_values
#print axioms Global366.Jet.baseTable_cost
#print axioms Global366.Jet.baseTable_attained
#print axioms Global366.Jet.baseTable_start
#print axioms Global366.Jet.branchTable_values
#print axioms Global366.Jet.branchTable_cost
#print axioms Global366.Jet.branchTable_attained
#print axioms Global366.Jet.branchTable_walk
