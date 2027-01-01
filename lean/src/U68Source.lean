import U68Probe
import U68Square

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
variable {ι : Type} {ω : Ultrafilter ι} {L : Series ω} {I : Sector}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {a : Plane} {P Q M : Probe L I Y} {ρ : Asymptotic ω}

/-- Restricted column laws still needed. Ideals in S above the master
cutoff are representatives for submodules of the finite frame. -/
structure Columns (a : Plane) (M : Probe L I Y) (ρ : Asymptotic ω)
    (D : Ideal ((prism p).R K)) (col : Ideal ((prism p).R K) → Probe L I Y) : Prop where
  interval : ∀ U, D ≤ U → U.FG → Probe.tap a ≤ col U ∧ col U ≤ M
  sum : ∀ U V, D ≤ U → U.FG → D ≤ V → V.FG → col (U ⊔ V) = col U ⊓ col V
  capacity : ∀ U, D ≤ U → U.FG → (col U).cap a = aLength p ((prism p).R K) (((prism p).R K) ⧸ U) • ρ

/-- Spectral 7249–7269, conditional on the frame inputs. There is no
assumption giving the order of the two jets or the strictness of length. -/
theorem lemma_6_11_from_columns (f : ∀ i, X i →+ Y i)
    {col : Ideal ((prism p).R K) → Probe L I Y} {n l : ℕ}
    (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hX : nu p w = max (nu p u) (nu p v)) (hk : 1 ≤ k)
    (hE : max ((p.val:ℝ)^s * nu p u) ((p.val:ℝ)^t * nu p v) ≤ (n:ℝ)*Real.log p.val)
    (hl : max j k+n-1 ≤ l)
    (hρ : ρ ≠ 0) (hc : Columns a M ρ (floorIdeal K w l) col)
    (hM : (M.pull a f).cap a = M.cap a) :
    let U := slotJet s g u j
    let V := slotJet t h v k
    let A := Supplies (col U) (col V)
    let B := Supplies ((col U).pull a f) ((col V).pull a f)
    let D := nu p v ≤ min (nu p u) (((j-k+1:ℕ):ℝ) * contact s g t h)
    (B ↔ A) ∧
    (A ↔ nu p v ≤ nu p u ∧ (slotXi (prism p) s g)^j ∈ V) ∧
    (k ≤ j → (D → A) ∧ (¬ p.val ∣ j.choose (k-1) → (A ↔ D))) := by
  let U := slotJet s g u j
  let V := slotJet t h v k
  have hU := floor_le s g hu hw (hX.symm ▸ le_max_left (nu p u) (nu p v) :
      nu p u ≤ nu p w) (max_le_iff.mp hE).1 (show j+n-1 ≤ l by omega)
  have hV := floor_le t h hv hw (hX.symm ▸ le_max_right (nu p u) (nu p v) :
      nu p v ≤ nu p w) (max_le_iff.mp hE).2 (show k+n-1 ≤ l by omega)
  have fgU := jet_fg s g u j
  have fgV := jet_fg t h v k
  obtain ⟨p0,p1⟩ := hc.interval U hU fgU
  obtain ⟨q0,q1⟩ := hc.interval V hV fgV
  have hQ : (col V).cap a = ((k:ℝ)*nu p v) • ρ := by
    rw [hc.capacity V hV fgV,length_of_refinement p _ _ k v (jet_refined t h hv k)]
  have hpq : (col V ⊓ col U).cap a = aLength p ((prism p).R K) (((prism p).R K) ⧸ (U ⊔ V)) • ρ := by
    rw [inf_comm,← hc.sum U V hU fgU hV fgV]
    exact hc.capacity _ (hU.trans le_sup_left) (Submodule.FG.sup fgU fgV)
  have ht := frame_test (s := s) (t := t) (g := g) (h := h) (j := j) hu hv hk hρ hQ hpq
  refine ⟨pull_supply f hM p0 p1 q0 q1,ht,fun hkj => ?_⟩
  have hr : Supplies (col U) (col V) ↔ U ≤ V := ht.trans (inclusion s g t h hu hv j hk).symm
  exact ⟨fun hd => hr.mpr (sufficient hne hu hv hk hkj hd),
    fun hbin => hr.trans (sharp hne hu hv hk hkj hbin)⟩

end
end Erdos366.Jets
