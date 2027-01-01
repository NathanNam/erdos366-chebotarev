import SK1582Raw
import SK1579End
import SK1580End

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
variable {κ : ℝ}

theorem primary1582 (ht : t.length + 1 = G) (hκ : 0 < κ) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    ∀ (x : Fin q.p.A × Alphabet d) (k : slots1557 G) (m : Fin d.mesh.N)
      (l : L) (g : Gal(E/ℚ)) (J : Band),
      (l,g,J) ∈ now d q.p (col1557 d p₀ t q x k) →
      J.lo ≤ (piece1567 d m).lo → (piece1567 d m).hi ≤ J.hi →
      let D := (piece1567 d m).scale _ (pos1579 d r.B r.t a v hκ k)
      ∃ U : Band, physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q a v x k m l g J mem lo hi D
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  let c := Real.exp (r.t (site1512 r.B (v k) (a k)) + offset1518 d)
  have cp : 0 < c := Real.exp_pos _
  have m0 : (l,g,J) ∈ now1512 d current (word1509Wide d p₀ t q x (a k)) := by
    rw [show a k = position1580 (by omega : 0 < G) k from rfl,letter1580 d p₀ t q ht]
    exact mem
  let R := entry1502 G c cp (l,g,J)
  have m1 : R ∈ (requested1510 r.B (s (a k)) (a k) (u (a k))).map
      (Erdos366.Phases.shift r.t) := by
    have perm := presentAt1512 d r.B (letter1518 d) r.t (v k) current (offset1518 d)
      r.translated (a k) (word1509Wide d p₀ t q x (a k))
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr m0,rfl⟩)
  have ins := installed1580 r.B s u (a k) (.inl rfl)
  have hr := List.map_subset (Erdos366.Phases.shift r.t) ins m1
  obtain ⟨U,hu,h₁,h₂⟩ := raw1582 d sys p₀ pr cap Z C shape current r t j ht x R hr
  refine ⟨U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change c * J.lo ≤ c / κ * (piece1567 d m).lo * κ
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left lo cp.le
  · rw [←h₂]
    change c / κ * (piece1567 d m).hi * κ ≤ c * J.hi
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left hi cp.le

theorem extra1582 (ht : t.length + 1 = G) (hκ : 0 < κ) (hc : 1 ≤ C) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d) (a : extra1577 r.B),
      let D := auxiliary1579 r.B r.t hc r.caps hκ a
      let g := extraAut1577 r.B a
      ∃ (l : L) (U : Band), physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q x a D g
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  have ins := installed1580 r.B s u a.1 (.inr rfl)
  let R := Erdos366.Phases.shift r.t (extraRaw1577 r.B a)
  have hm : R ∈ (initial r.B s u G).map (Erdos366.Phases.shift r.t) :=
    List.mem_map.mpr ⟨_,ins (extraMem1577 r.B a),rfl⟩
  obtain ⟨U,hu,h₁,h₂⟩ := raw1582 d sys p₀ pr cap Z C shape current r t j ht x R hm
  refine ⟨R.leaf,U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change R.lo ≤ κ⁻¹ * R.lo * κ
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]
  · rw [←h₂]
    change κ⁻¹ * R.hi * κ ≤ R.hi
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primary1582
#print axioms Erdos366.Skeleton.Neutral.extra1582
