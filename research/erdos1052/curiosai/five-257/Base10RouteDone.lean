import Base10Route0
import Base10Route1
import Base10Route2
import Base10Route3
import Base10Route4
import Base10Route5
import Base10Route6
import Base10Route7
namespace OMA.UnitaryForest.Base10
theorem forced_cover {P : Finset ℕ} (E : ColorEvidence P (2/K) 2)
    (start : St P [3,5,7,19,31,223] 2) : Routed (·∈P) := by
  by_contra denied
  have h0 : Reachable P [([3,5,7,19,31,223],2)] := ⟨([3,5,7,19,31,223],2),by simp,start⟩
  have h1 := route_0 E denied h0
  have h2 := route_1 E denied h1
  have h3 := route_2 E denied h2
  have h4 := route_3 E denied h3
  have h5 := route_4 E denied h4
  have h6 := route_5 E denied h5
  have h7 := route_6 E denied h6
  have h8 := route_7 E denied h7
  have h9 := route_8 E denied h8
  have h10 := route_9 E denied h9
  have h11 := route_10 E denied h10
  have h12 := route_11 E denied h11
  have h13 := route_12 E denied h12
  have h14 := route_13 E denied h13
  have h15 := route_14 E denied h14
  have h16 := route_15 E denied h15
  have h17 := route_16 E denied h16
  have h18 := route_17 E denied h17
  have h19 := route_18 E denied h18
  have h20 := route_19 E denied h19
  have h21 := route_20 E denied h20
  have h22 := route_21 E denied h21
  have h23 := route_22 E denied h22
  have h24 := route_23 E denied h23
  have h25 := route_24 E denied h24
  have h26 := route_25 E denied h25
  have h27 := route_26 E denied h26
  have h28 := route_27 E denied h27
  have h29 := route_28 E denied h28
  have h30 := route_29 E denied h29
  have h31 := route_30 E denied h30
  have h32 := route_31 E denied h31
  have h33 := route_32 E denied h32
  have h34 := route_33 E denied h33
  have h35 := route_34 E denied h34
  have h36 := route_35 E denied h35
  have h37 := route_36 E denied h36
  have h38 := route_37 E denied h37
  have h39 := route_38 E denied h38
  have h40 := route_39 E denied h39
  have h41 := route_40 E denied h40
  have h42 := route_41 E denied h41
  have h43 := route_42 E denied h42
  have h44 := route_43 E denied h43
  have h45 := route_44 E denied h44
  have h46 := route_45 E denied h45
  have h47 := route_46 E denied h46
  have h48 := route_47 E denied h47
  have h49 := route_48 E denied h48
  have h50 := route_49 E denied h49
  have h51 := route_50 E denied h50
  have h52 := route_51 E denied h51
  have h53 := route_52 E denied h52
  have h54 := route_53 E denied h53
  have h55 := route_54 E denied h54
  have h56 := route_55 E denied h55
  have h57 := route_56 E denied h56
  have h58 := route_57 E denied h57
  have h59 := route_58 E denied h58
  have h60 := route_59 E denied h59
  have h61 := route_60 E denied h60
  have h62 := route_61 E denied h61
  simpa [Reachable] using h62
end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.forced_cover
