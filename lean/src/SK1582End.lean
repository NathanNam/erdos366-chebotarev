import SK1582Count
import SK1582Item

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
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
open Erdos366.CoordinateGate
variable {κ : ℝ}

theorem covers1582 (ht : t.length + 1 = G) (hκ : 0 < κ) (hc : 1 ≤ C)
    (hcur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (M : slots1557 G → Rows d) (y : slots1557 G → Fin (Count d)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    let D := physical1579 d r.B r.t a v hc r.caps hκ
    let o := height1569 (H:=extra1577 r.B) d M y
    ∀ (g : Gal(E/ℚ)) (i), i ∈ tests1569 d M y (extraAut1577 r.B) g →
    ∀ x : Fin q.p.A × Alphabet d,
      (match i with
      | .inl l => active185 d g (middle1567 d l.2) (o g i) (col1557 d p₀ t q x l.1)
      | .inr _ => True) →
      ∃ (w : L → ℕ) (U : L → Band),
        o g i ≤ Erdos366.CoordinateGate.total w r.tree ∧ Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q a v D o g i hi x hx
  let Q := fun l (U : Band) => physical1576 d g q.p x.1 x.2 l U ∧
    Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc U.lo U.hi
  suffices goal : ∃ w : L → ℕ, o g i ≤ ∑ l, w l ∧ (∀ l, w l ≤ 1) ∧
      ∀ l, 0 < w l → ∃ U, Q l U by
    obtain ⟨w,lo,up,bds⟩ := goal
    obtain ⟨U,h₁,h₂,h₃⟩ := setCover1582 w r.tree r.sep r.all Q _ lo up bds
    refine ⟨w,U,h₁,h₂,?_⟩
    intro l hl
    obtain ⟨⟨p,s⟩,e⟩ := h₃ l hl
    exact ⟨p,s,e⟩
  unfold Q
  cases i with
  | inl z =>
    obtain ⟨w,lo,up,m⟩ := active1580 d q.p g z.2 (hcur q.p rfl)
      (col1557 d p₀ t q x z.1) _ hx
    refine ⟨w,lo,up,?_⟩
    intro l hl
    obtain ⟨J,hJ,hlo,hhi⟩ := m l hl
    exact primary1582 d sys p₀ pr cap Z C shape current r t j ht hκ x z.1 z.2 l g J hJ hlo hhi
  | inr z =>
    have he : extraAut1577 r.B z = g := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
    obtain ⟨l,U,hm,hs⟩ := extra1582 d sys p₀ pr cap Z C shape current r t j ht hκ hc x z
    rw [he] at hm
    refine ⟨fun i => if i = l then 1 else 0,?_,?_,?_⟩
    · change 1 ≤ ∑ i : L, if i = l then (1:ℕ) else 0
      simp
    · intro i
      change (if i = l then (1:ℕ) else 0) ≤ 1
      split <;> omega
    · intro y hy
      by_cases e : y = l
      · subst y
        exact ⟨U,hm,hs⟩
      · simp [e] at hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.covers1582
