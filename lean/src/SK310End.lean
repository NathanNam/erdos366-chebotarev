import SK310Rows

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


open Global366.SymStep Global366.GainLink.Packet
open scoped BigOperators
variable (f : S → Profile (Aut E))

variable (n : ℕ) {c z : E}

def form310 (h : exact310 f n) (hdet : x*z-y*c = 1) :
    Triangular (system310 f n h hdet) x y where
  priority i := (Fintype.equivFin (Option S) i).val
  unique := Fin.val_injective.comp (Fintype.equivFin (Option S)).injective
  c := c
  d := z
  unimodular := hdet
  later g _ _ i _ j hij := separate310 g i j (by
    intro he
    rw [he] at hij
    exact lt_irrefl _ hij)
  scalar _ _ _ s _ := by
    change (if s = s then (1:E) else 0) = 1
    simp
  leading _ _ _ _ _ _ := rfl

omit [IsGalois ℚ E] in
theorem zeroLog310 (h : exact310 f n) (hdet : x*z-y*c = 1) (g : Aut E) (u : ℝ) :
    (system310 f n h hdet).slotLog g u = 0 := by
  have he (b : ℕ) : (system310 f n h hdet).levelDet g u b = 1 := by
    unfold RowSystem.levelDet
    split
    · split
      · exact (basis310 f n g u b h hdet _ _).property
      · rfl
    · rfl
  simp [RowSystem.slotLog,he,RowSystem.avgLog]

omit [IsGalois ℚ E] in
/-- Any bounded scalar tables on the same mesh fit a genuine regular
presentation. No assertion about the energy budget is needed for the
short-row tests. -/
theorem insert310 (D : Mesh) (hx : Nonrational x y)
    (hc : ∀ i, D.Step (fun g u => finalOrders f n g u i))
    (hb : ∀ s g u, 0 < u → f s g u ≤ 3*n) :
    ∃ p : Presentation x y (letters310 E S n) S (Diagonal.Leaves n) n,
      p.mesh = D ∧ p.scalar = f ∧ p.Regular ∧ p.rows.logdet = 0 := by
  have h := count310 f n hb
  have hd := Diagonal.complete hx
  let p : Presentation x y (letters310 E S n) S (Diagonal.Leaves n) n :=
    { mesh := D
      someRows := Fintype.card_pos
      twoLeaves := Diagonal.leaves_two n
      depth := fun _ => 3*n+1
      positive := fun _ => Nat.succ_pos _
      kraft := Diagonal.equal_shares n
      marked := marked310 f n
      scalar := f
      leafStep := cells310 f n D hc
      scalarStep := fun s => hc (.inr s)
      rows := system310 f n h hd
      form := form310 f n h hd
      logInt := by intro g; simp [zeroLog310]
      Λ := operatorConst (system310 f n h hd)
      bound := operator_bound _ }
  refine ⟨p,rfl,rfl,fun _ _ _ _ _ => rfl,?_⟩
  change (system310 f n h hd).logdet = 0
  simp [RowSystem.logdet,zeroLog310]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.form310
#print axioms Erdos366.Skeleton.Neutral.zeroLog310
#print axioms Erdos366.Skeleton.Neutral.insert310
