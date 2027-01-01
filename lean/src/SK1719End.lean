import SK1706End
import SK1655End
import SK1678End
import SK1694End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

open Erdos366.QuotientTerm Erdos366.SingleRuns Erdos366.Paths
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 2250000
set_option maxRecDepth 23000
local notation "F₀" => Alphabet d ⊕ Y₀

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥(blank1593 d (Extra (Padded d))).positiveMass → Labels E L)
  (r : Run1530 (blank1593 d (Extra (Padded d))) sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide (blank1593 d (Extra (Padded d))) G cap))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

theorem current1719 (ht : t.length < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ)
    (hcur : ∀ {n₀ : ℕ} (p : Plan D₀ n₀), p.current = current → currentBands D₀ p)
    (hU : (G:ℝ)^250 ≤ (G:ℝ)^300 / 3^depth shape) :
    let W := newer1694 D₀ r.B r.t ⟨t.length,ht⟩ κ hκ
    let J := max 1 (Fintype.card L)
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin (G^2), 1 ≤ N ∧ ∀ r' s : ℕ, J+N-1 ≤ r' → r' < s →
    N ≤ v.resPrime.val^(s-r') →
    let q := schedule1530 D₀ sys p₀ pr cap Z₀ C shape current r t j
    let V := restrictTo D₀ q.p (spare1595 d Y₀)
    let e := ∑ _ : Fin q.p.A × F₀, phase1503 E r.tree G
    (∀ m, (W (j,m)).hi*(G:ℝ)^250 ≤ Erdos366.Rho.top v.resPrime N r' s) ∧
    ∃ (B : Read Z.series (fun _ => V.env)) (c a : Family V.Ω),
      B.Realizes (fun k => a (Z.series.lab k)) ∧
      (V.background.read Z).Realizes (fun k => c (Z.series.lab k)) ∧
      Covers Z V.env c a e ∧
      ∀ (R : Read Z.series (fun _ => V.env)), B ≤ R → V.markers.read Z ≤ R →
      ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (i : Fin (Fintype.card L))
        (x : Alphabet d), active185 d g (middle1567 d m) (i.val+1) x →
      ∀ (α : Fin q.p.A) (b : Fin (batch G)) (H : ℝ), 0 ≤ H → H ≤ (G:ℝ)^250 →
        jet1559 V Z g (i.val+1) r' s (W (j,m)) H
          (signal V α b (ident1615 E F₀ (Sum.inl x))) ≤ R := by
  intro W J
  refine eventually_all.mpr fun j => ?_
  let u := spare1595 d Y₀
  have hg : 0 < G := (Nat.zero_le _).trans_lt ht
  obtain ⟨P,realP,_⟩ := supply1692 D₀ sys p₀ pr cap Z₀ C shape current r t j Z u hg hd hκ
  obtain ⟨c,a,hB,hR,hc⟩ := coverCost1655 D₀ sys p₀ pr cap Z₀ C shape current r t j u Z P realP
  have pass := supplied1706 D₀ sys p₀ pr cap Z₀ C shape current r t j Z u ht hd hκ
    hcur ((G:ℝ)^250) (by positivity) (by rw [r.dep]; exact hU)
  filter_upwards [pass] with N ready
  refine ⟨ready.1,?_⟩
  intro r' s hr hs hn q V e
  obtain ⟨top,active⟩ := ready.2 r' s hr hs hn
  refine ⟨top,_,c,a,hB,hR,hc,?_⟩
  intro R hb hm g m i x₀ hx α b H hh hlim
  have mark : active185 D₀ g (middle1567 D₀ m) (i.val+1) (u (Sum.inl x₀)) := by
    obtain ⟨z,rfl,hw⟩ := hx
    exact ⟨z,rfl,hw⟩
  have full := (active P R realP (fun x => (Finset.le_sup (f:=P) (Finset.mem_univ x)).trans hb)
    hm g m (i.val+1) (Nat.succ_pos _) (Sum.inl x₀) mark α b).2
  have order : i.val+1 ≤ J := i.isLt.trans_le (le_max_right _ _)
  have less := lower1678 (Z:=Z) (I:=V.out) (g:=g) (D:=W (j,m)) hκ (Nat.succ_pos i.val)
    ready.1 ((Nat.sub_le_sub_right (Nat.add_le_add_right order N) 1).trans hr) hs
    (le_refl (0:ℝ)) hh hlim (by rw [zero_add]; exact top m)
  rw [zero_add] at less
  have typed : V.env.Typed V.out (fun y => modO (v.resPrime.val^r')
      (signal V α b (ident1615 E F₀ (Sum.inl x₀)) y)) :=
    fun _ _ h => congrArg _ ((literal V α b (ident1615 E F₀ (Sum.inl x₀))).typed h)
  exact le_trans (Probe.read_mono (.of_forall fun _ => typed) less) full

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.current1719
