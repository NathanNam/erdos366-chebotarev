import OwnerStep

/-! A single owner-priced witness for every label, positive frequency,
cutoff, and infinite place along the complete exchange schedule. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
variable {A : Net K Z n} {r : InfinitePlace K → A.S → ℝ}

theorem extend_owned {es : List (Event (Aut K))}
    (hb : Balances A x y p cl v r) (ho : Owned A x y c d r)
    (hc : A.Corner) (hr : Runs p cl v es w) :
    let A' := extend p cl x y c d A v es
    ∃ r' : InfinitePlace K → A'.S → ℝ, Balances A' x y p cl w r' ∧ Owned A' x y c d r' := by
  induction es generalizing A v with
  | nil =>
    rw [Runs] at hr
    subst w
    exact ⟨r,hb,ho⟩
  | cons e es ih =>
    rw [Runs] at hr
    rw [extend]
    refine ih (hb.append c d hr.1) (ho.append p cl v e hc) ?_ hr.2
    intro i j
    exact (corner_mul A.X (pick (e.Selected p cl n) (mono n x y c d e.who))
      (place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)) e.up i j).trans (hc i j)

theorem full_owned (x y c d : K) (p : Z → Spec) (cl : Z → Aut K)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let A := matrix n p cl x y c d (schedule d₀ n J J)
    ∃ r : InfinitePlace K → A.S → ℝ,
      Balances A x y p cl (goal p n) r ∧ Owned A x y c d r := by
  apply extend_owned (A := beginNet K Z n) (r := fun _ _ => 0) _ _ _
    (complete p cl d₀ hj he)
  · intro u z k
    unfold incoming outgoing coordsPrice
    rw [fullSubtotal,fullSubtotal]
    exact congrArg (· + subtotal (fun _ : Empty => 0) (fun _ => 0) k)
      (gs_initial n k ((p z).base n) (costAt x y u (cl z))).symm
  · intro s
    exact Empty.elim s
  · intro i j
    simp [beginNet,Matrix.one_apply]

theorem owners (x y c d : K) (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let A := construct x y c d n J d₀
    ∃ r : InfinitePlace K → A.S → ℝ,
      (∀ v z k, subtotal (A.incoming allPieces z) (coordsPrice n (r v) 0) k =
        subtotal (A.outgoing (goal allPieces n) z) (coordsPrice n (r v) (costAt x y v (label z))) k) ∧
      Owned A x y c d r :=
  full_owned x y c d allPieces label d₀ hj he

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms extend_owned
#print axioms full_owned
#print axioms owners
