theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro b q j h17 _ hb hq _ _ hmax
  dsimp only
  intro bound odd abundant primitive _ many
  exact OddValuation17.factorized_classification_of_classifier
    OddValuation17.cofactor_classification b q j h17 hb hq hmax
    bound odd abundant primitive many
