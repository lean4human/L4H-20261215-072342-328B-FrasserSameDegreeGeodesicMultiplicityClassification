import Target

def e328bL : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

def e328bI (p b : Fin 7) : Prop := p ∈ e328bL b

instance e328bI_dec (p b : Fin 7) : Decidable (e328bI p b) := by
  unfold e328bI; infer_instance

theorem e328b_design : frasserSameDegree_IsDesign e328bI 3 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have h : ∀ p q : Fin 7, p ≠ q → ∃ b, (e328bI p b ∧ e328bI q b) ∧
        ∀ b', (e328bI p b' ∧ e328bI q b') → b' = b := by decide +kernel
    exact h
  · have h : ∀ b c : Fin 7, b ≠ c → ∃ p, (e328bI p b ∧ e328bI p c) ∧
        ∀ p', (e328bI p' b ∧ e328bI p' c) → p' = p := by decide +kernel
    exact h
  · intro p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert p
    decide
  · intro b
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert b
    decide

def e328bE : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]

def e328bA (a b : Fin 10) : Prop := (a.val, b.val) ∈ e328bE ∨ (b.val, a.val) ∈ e328bE

instance e328bA_dec (a b : Fin 10) : Decidable (e328bA a b) := by
  unfold e328bA; infer_instance

def e328bP : SimpleGraph (Fin 10) where
  Adj := e328bA
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel e328bP.Adj := fun a b => e328bA_dec a b

theorem e328b_unique : ∀ x y : Fin 10, x ≠ y → ¬ e328bP.Adj x y →
    ∃ z, e328bP.Adj x z ∧ e328bP.Adj z y ∧ ∀ z', e328bP.Adj x z' → e328bP.Adj z' y → z' = z := by
  decide +kernel

theorem e328b_geo {x y z : Fin 10} (hxy : x ≠ y) (hn : ¬ e328bP.Adj x y)
    (hxz : e328bP.Adj x z) (hzy : e328bP.Adj z y)
    (hu : ∀ z', e328bP.Adj x z' → e328bP.Adj z' y → z' = z) :
    frasserSameDegree_geodesicCount e328bP x y = 1 := by
  unfold frasserSameDegree_geodesicCount
  have hlow : ∀ w : e328bP.Walk x y, 2 ≤ w.length := by
    intro w
    by_contra hlt
    have h01 : w.length = 0 ∨ w.length = 1 := by omega
    rcases h01 with h | h
    · exact hxy (SimpleGraph.Walk.eq_of_length_eq_zero h)
    · exact hn (SimpleGraph.Walk.adj_of_length_eq_one h)
  let w0 : e328bP.Walk x y := .cons hxz (.cons hzy .nil)
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨w0, fun w' => hlow w'⟩, ?_⟩
  rintro ⟨w, hw⟩
  have hlen : w.length = 2 := le_antisymm (hw w0) (hlow w)
  apply Subtype.ext
  show w = w0
  clear hw
  cases w with
  | nil => exact absurd rfl hxy
  | cons h1 w1 =>
    cases w1 with
    | nil => exact absurd h1 hn
    | cons h2 w2 =>
      cases w2 with
      | nil =>
        have := hu _ h1 h2
        subst this
        rfl
      | cons h3 w3 =>
        simp [SimpleGraph.Walk.length_cons] at hlen

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hdiam : ∀ u v : Fin 10, u = v ∨ e328bP.Adj u v ∨ ∃ z, e328bP.Adj u z ∧ e328bP.Adj z v := by
    decide +kernel
  have hconn : e328bP.Connected := by
    refine (SimpleGraph.connected_iff _).mpr ⟨fun u v => ?_, ⟨0⟩⟩
    rcases hdiam u v with rfl | huv | ⟨z, huz, hzv⟩
    · rfl
    · exact huv.reachable
    · exact huz.reachable.trans hzv.reachable
  have hdeg : ∀ x : Fin 10, Nat.card {y : Fin 10 // e328bP.Adj x y} = 3 + 1 - 1 := by
    intro x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert x
    decide
  have hmult : frasserSameDegree_HasMaximumMultiplicity e328bP 1 := by
    refine ⟨fun x y hxy hn => ?_, ⟨0, 2, by decide, by decide, ?_⟩⟩
    · obtain ⟨z, hxz, hzy, hu⟩ := e328b_unique x y hxy hn
      exact (e328b_geo hxy hn hxz hzy hu).le
    · obtain ⟨z, hxz, hzy, hu⟩ := e328b_unique 0 2 (by decide) (by decide)
      exact e328b_geo (by decide) (by decide) hxz hzy hu
  obtain ⟨J, hJ, ⟨e⟩⟩ := h 7 3 1 e328bI le_rfl one_pos e328b_design 10 e328bP hconn hdeg hmult
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_sum, Nat.card_prod, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype J),
    Nat.card_sigma] at hc
  simp only [hJ.2.2.2.1, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  simp at hc
