import ScanSlack

/-! Orders at an exterior slot in the scalar operations of §9. The carry
orders here may be positive. The continuing source line and the displaced
symmetric line vanish here. All nonzero orders stay in scalar residues. -/
namespace Global366.SlotEnergy.Component
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Each comparison keeps the minimum and emits the maximum. -/
def runSink : ℕ → List ℕ → ℕ × List ℕ
  | a, [] => (a, [])
  | a, t :: rest =>
    let out := runSink (min a t) rest
    (out.1, max a t :: out.2)

/-- Holding for every prefix, this also gives the sign of every exterior
gap. The fresh orders occur unchanged, in their original order. -/
theorem runSink_exterior (a : ℕ) (ts : List ℕ) (h : ∀ t ∈ ts, a ≤ t) :
    runSink a ts = (a, ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [runSink, min_eq_left ht, max_eq_right ht, hs]

/-- The final minimum is also residue. Record it first. -/
def sinkResidue (a : ℕ) (ts : List ℕ) :=
  (runSink a ts).1 :: (runSink a ts).2

theorem sinkResidue_exterior (a : ℕ) (ts : List ℕ) (h : ∀ t ∈ ts, a ≤ t) :
    sinkResidue a ts = a :: ts := by
  rw [sinkResidue, runSink_exterior a ts h]

theorem displaced_exterior (ts : List ℕ) :
    runSink 0 ts = (0,ts) ∧ sinkResidue 0 ts = 0 :: ts :=
  ⟨runSink_exterior 0 ts (fun _ _ => Nat.zero_le _),
   sinkResidue_exterior 0 ts (fun _ _ => Nat.zero_le _)⟩

section
variable {I : Type} [Fintype I]

/-- One slot of an additive extension. For the actual carry, d i is
the value of the truncated indicator for cell and side i at this slot. -/
def orderAtSlot (d b : I → ℕ) := ∑ i, b i * d i

theorem orderAtSlot_mono (d : I → ℕ) {b c : I → ℕ} (h : b ≤ c) :
    orderAtSlot d b ≤ orderAtSlot d c :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

/-- Step j+1 of a K-step interpolation rounded down. -/
def rounded (K : ℕ) (x y : I → ℕ) (j : Fin K) (i : I) :=
  ((K-(j.val+1))*x i + (j.val+1)*y i)/K

omit [Fintype I] in
theorem rounded_above (K : ℕ) {b x y : I → ℕ} (hx : b ≤ x) (hy : b ≤ y)
    (j : Fin K) : b ≤ rounded K x y j := by
  intro i
  unfold rounded
  have hj : j.val+1 ≤ K := j.isLt
  apply (Nat.le_div_iff_mul_le (show 0 < K by omega)).mpr
  calc
    b i * K = (K-(j.val+1))*b i + (j.val+1)*b i := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (hx i)) (Nat.mul_le_mul_left _ (hy i))

def stageOrders (d : I → ℕ) (K : ℕ) (x y : I → ℕ) :=
  List.ofFn (fun j : Fin K => orderAtSlot d (rounded K x y j))

def freshOrders (d : I → ℕ) (K : ℕ) (H L b : I → ℕ) :=
  stageOrders d K H L ++ stageOrders d K L b

theorem fresh_above (d : I → ℕ) (K : ℕ) {H L b : I → ℕ}
    (hb : b ≤ L) (hl : L ≤ H) :
    ∀ t ∈ freshOrders d K H L b, orderAtSlot d b ≤ t := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact orderAtSlot_mono d (rounded_above K (hb.trans hl) hb j)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact orderAtSlot_mono d (rounded_above K hb le_rfl j)

theorem two_stage_exterior (d : I → ℕ) (K : ℕ) {H L b : I → ℕ}
    (hb : b ≤ L) (hl : L ≤ H) :
    runSink (orderAtSlot d b) (freshOrders d K H L b) =
      (orderAtSlot d b, freshOrders d K H L b) :=
  runSink_exterior _ _ (fresh_above d K hb hl)

/-- The first indicator ZT vanishes externally, and so does the
indicator term in D_L+ZS. The two maxima pass to separate sinks. -/
def exteriorSource (u v : ℕ) (xs ys : List ℕ) : ℕ × List ℕ :=
  (min (min 0 u) v, sinkResidue (max 0 u) xs ++ sinkResidue (max (min 0 u) v) ys)

theorem exteriorSource_eq (u v : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, u ≤ x) (hy : ∀ y ∈ ys, v ≤ y) :
    exteriorSource u v xs ys = (0, (u :: xs) ++ (v :: ys)) := by
  simp only [exteriorSource, Nat.zero_min, Nat.zero_max,
    sinkResidue_exterior u xs hx, sinkResidue_exterior v ys hy]

/-- A source's first sink has both initial prescriptions Z. The second
sink has lower prescription H and upper prescription B, with H ≤ B
(in the application B is L+Z on variable sides and H otherwise). -/
theorem two_sink_source (d : I → ℕ) (K : ℕ) {L H Z B : I → ℕ}
    (hl : L ≤ H) (hz : H ≤ Z) (hb : H ≤ B) :
    exteriorSource (orderAtSlot d H) (orderAtSlot d L)
      (freshOrders d K Z Z H) (freshOrders d K B H L) =
      (0, (orderAtSlot d H :: freshOrders d K Z Z H) ++
          (orderAtSlot d L :: freshOrders d K B H L)) :=
  exteriorSource_eq _ _ _ _ (fresh_above d K hz le_rfl) (fresh_above d K hl hb)

end

/-- This covers counts at each positive level, total mass and squares,
with the initial zero-order indicator omitted from the input list. -/
theorem exterior_conservation (u v : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, u ≤ x) (hy : ∀ y ∈ ys, v ≤ y) (f : ℕ → ℕ) :
    ((exteriorSource u v xs ys).2.map f).sum =
      (((u :: xs) ++ (v :: ys)).map f).sum := by
  rw [exteriorSource_eq u v xs ys hx hy]

/-- Including the initial source indicator, the *entire* list of row
orders is unchanged after identifying the first position with the
continuing line. At any positive cut that position is inactive. -/
theorem exterior_active (u v : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, u ≤ x) (hy : ∀ y ∈ ys, v ≤ y)
    (k : ℕ) (hk : 0 < k) :
    (exteriorSource u v xs ys).1 < k ∧
    (exteriorSource u v xs ys).2.filter (fun a => decide (k ≤ a)) =
      (0 :: ((u :: xs) ++ (v :: ys))).filter (fun a => decide (k ≤ a)) := by
  rw [exteriorSource_eq u v xs ys hx hy]
  simp [hk, Nat.not_le.mpr hk]

end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.two_stage_exterior
#print axioms Global366.SlotEnergy.Component.two_sink_source
#print axioms Global366.SlotEnergy.Component.displaced_exterior
#print axioms Global366.SlotEnergy.Component.exterior_conservation
#print axioms Global366.SlotEnergy.Component.exterior_active
