import SK1687End
import SK1694Chart
import SK1689End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Finset
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2800000
set_option maxRecDepth 21000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem pastCover1697 (ht : t.length < G) (hκ : 0 < κ) (hc : 1 ≤ C)
    (hcur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let m : Fin G := ⟨t.length,ht⟩
    let M := fun i : used1689 G t.length => pastRows1682 d t i.val
    let J := filled1689 r.B (t.length+1)
    let τ := fun i : J => extraAut1577 r.B i.val
    let D := older1694 d r.B r.t (picks1509Wide d t j) m hc r.caps hκ
    ∀ α : Fin q.p.A,
    let y := fun i : used1689 G t.length => key1656 d p₀ t q α i.val
    let o := height1569 (H:=J) d M y
    ∀ (g : Gal(E/ℚ)) i, i ∈ tests1569 d M y τ g →
    ∀ x : Fin q.p.A × Alphabet d,
      (match i with
      | .inl z => active185 d g (middle1567 d z.2) (o g i) (q.word x.1 z.1.val)
      | .inr _ => True) →
      ∃ (w : L → ℕ) (U : L → Band),
        o g i ≤ Erdos366.CoordinateGate.total w r.tree ∧ Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q m M J τ D α y o g i hi x hx
  let M' : slots1557 G → Rows d := Sum.elim (pastRows1682 d t) (fun _ => reserveRows187 d)
  let y' : slots1557 G → Fin (Count d) := Sum.elim (key1656 d p₀ t q α) (fun _ => firstIdx187 d)
  have cov := covers1687 d sys p₀ pr cap Z₀ C shape current r t j ht hκ hc hcur M' y'
  rcases i with ⟨k,b⟩|a
  · have hi' := Finset.inl_mem_disjSum.mp hi
    have h' : (Sum.inl k.val,b) ∈ cells1568 d M' y' g :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi').2⟩
    exact cov g (.inl (.inl k.val,b)) (Finset.inl_mem_disjSum.mpr h') ⟨k.val,rfl,k.property⟩ x hx
  · have hi' := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
    exact cov g (.inr a.val) (Finset.inr_mem_disjSum.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)) a.property x trivial

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pastCover1697
