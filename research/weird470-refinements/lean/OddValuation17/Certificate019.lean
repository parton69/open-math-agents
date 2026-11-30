import OddValuation17.Certificate018

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk152 : Certificate := (E (P (P (S (State.search 343 400 13 4) chunk117) (E (J 19 (P (P (P (P (S (State.search 3773 4800 29 3) chunk123) D) D) (E (J 227 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 86779 115200 327 2) chunk124) D) D) D) D) (E (J 815 D) D)) D) (E (J 841 D) D)) (E (J 857 D) D)) D) (E (J 889 D) D)) D) D) D) D) D) D) (E (J 1031 D) D)) D) D) D) D) (E (J 1177 D) D)) (E (J 1213 D) D)) D) (E (J 1293 D) D)) D) D) (E (J 1441 D) D)) (E (J 1501 D) D)) D) D) (E (J 1717 D) D)) D) D) (E (J 2025 D) D)) D) D) (E (J 2495 D) D)) D) D) D) D) (E (J 4233 D) D)) (E (J 4959 D) D)) D) D) (E (J 10601 D) D)) D) (E (J 50803 D) D))) (E (J 389 D) (E (J 401 D) D)))) D)) (S (State.power 343 400 11 2 3) chunk128))) D) (E (P (P (S (State.search 2401 2801 13 4) chunk138) (E (J 19 (P (P (P (P (S (State.search 26411 33612 29 3) chunk141) D) D) (E (J 247 D) (E (J 451 D) (E (J 467 D) D)))) D)) (E (J 25 (P (P (P (P (P (P (P (P (S (State.search 290521 372533 43 3) chunk142) (E (J 65 (P (P (P (P (P (P (P (P (P (P D D) (E (J 337 D) D)) D) (E (J 423 D) D)) D) D) (E (J 751 D) D)) (E (J 1053 D) D)) D) (E (J 8355 D) D))) D)) D) (E (J 79 (P (P (P (P D D) D) (E (J 2577 D) D)) D)) D)) D) D) (E (J 135 D) D)) (E (J 193 D) D)) D)) (E (J 25 (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 223 D) D)) D)) (E (J 25 D) D))))) D) (S (State.power 1 1 7 5 4) chunk151)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk152 : (State.power 1 1 7 3 4).Closed :=
  checkCertificate_sound cert_chunk152 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk153 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) (E (P (P D (E D (E (P D (E D (E D D))) (E (P D (E D D)) D)))) D) (E (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P D (E D D)) D) D)))))) (E (P (P (P D (E (P D (E (P D D) (E (P D D) (E (P D D) (E (P D D) (E (P D D) D)))))) (E (P D (E (P D D) (E (P D D) (E (P D D) (E (P D D) D))))) (E (P D (E (P D D) (E (P D D) (E (P D D) D)))) (E (P D (E (P D D) (E (P D D) D))) (E (P D (E (P D D) D)) D)))))) D) (E (P (S (State.search 143 168 17 3) chunk0) D) (E (P (S (State.search 1859 2196 17 3) chunk1) D) (E (P (S (State.search 24167 28560 17 3) chunk2) D) (S (State.power 11 12 13 4 3) chunk3))))) (S (State.power 1 1 11 2 4) chunk11))) D) (E (P (P (S (State.search 7 8 13 4) chunk33) (E (J 13 (P (P (S (State.search 77 96 19 3) chunk39) (E (J 99 (P (P (P (P (P (P (P (P (S (State.search 1309 1728 117 2) chunk40) D) (E (J 855 D) (E (J 915 D) D))) D) (E (J 1179 D) (E (J 1307 D) D))) (E (J 1473 D) (E (J 1689 D) D))) D) (E (J 3135 D) (E (J 4431 D) D))) (E (J 7775 D) (E (J 31709 D) D)))) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 22253 29472 181 2) chunk41) (E (J 871 D) D)) D) D) (E (J 1047 D) D)) D) D) (E (J 1337 D) D)) D) (E (J 1661 D) D)) D) D) (E (J 2709 D) D)) D) D) (E (J 8505 D) D)) (E (J 34173 D) D))) (E (J 151 (P (P (S (State.search 378301 501120 157 2) chunk42) D) D)) (E (J 151 D) (E (J 151 D) D)))))) D)) (S (State.power 7 8 11 2 3) chunk59))) D) (E (P (P (P (P (S (State.search 49 57 17 4) chunk69) D) (E (J 15 (S (State.search 637 798 17 3) chunk77)) (S (State.power 49 57 13 2 3) chunk85))) (S (State.power 49 57 11 1 3) chunk101)) D) (S (State.power 1 1 7 3 4) chunk152))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk153 : (State.search 1 1 7 5).Closed :=
  checkCertificate_sound cert_chunk153 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk154 : Certificate := (P (P (P (P (P D D) (E (P (P (P D (E (J 45 D) (E (J 47 D) (E (J 47 D) D)))) (E (J 47 D) (E (J 49 D) (E (J 49 D) D)))) D) (E (P (P (P D (E (J 47 D) (E (J 49 D) D))) (E (J 49 D) (E (J 51 D) D))) D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (J 59 D) (E (J 61 D) (E (J 61 D) D)))) (E (J 63 D) (E (J 67 D) (E (J 67 D) D)))) D) (E (J 77 D) (E (J 81 D) (E (J 81 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) (E (J 57 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (J 67 D) (E (J 71 D) D))) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) (E (P (P (P D (E (J 83 D) D)) D) D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk154 : (State.search 145 180 31 3).Closed :=
  checkCertificate_sound cert_chunk154 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk155 : Certificate := (E (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P (P (P D D) (E (J 47 D) (E (J 49 D) D))) (E (J 51 D) (E (J 53 D) D))) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (J 69 D) (E (J 71 D) D))) D) (E (J 83 D) (E (J 89 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (P (P (P D (E (J 91 D) D)) D) D) D)))) (E (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 47 (P D D)) D)) (E (J 51 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) (E (P (P (P (P D D) (E (J 91 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 83 D) D)) D) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk155 : (State.power 5 6 29 2 3).Closed :=
  checkCertificate_sound cert_chunk155 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk156 : Certificate := (P (P (P (P (P D D) (E (P (P (P D D) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (P (P (P D D) (E (J 55 D) (E (J 55 D) D))) D) (E (P (P (P D D) (E (J 55 D) D)) D) D)))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 57 D) (E (J 57 D) D)))) D) (E (J 63 D) (E (J 65 D) (E (J 65 D) D)))) (E (P (P (P (P (P D D) D) (E (J 59 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 67 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) D)))) D) (E (P (P (P (P (P (P (P (P D (E (J 57 D) (E (J 57 (P D (E D D))) (E (J 59 D) D)))) D) D) (E (J 65 D) (E (J 67 D) (E (J 67 D) D)))) D) (E (J 75 D) (E (J 79 D) (E (J 79 D) D)))) (E (J 83 D) (E (J 87 D) (E (J 87 D) D)))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (J 87 D) (E (J 93 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 87 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk156 : (State.search 115 144 37 3).Closed :=
  checkCertificate_sound cert_chunk156 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk157 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) (E (J 69 D) D)))) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) D) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) D) D) (E (J 99 D) (E (J 105 D) (E (J 105 D) D)))) D) (E (J 123 D) (E (J 133 D) (E (J 133 D) D)))) (E (J 143 D) (E (J 157 D) (E (J 157 D) D)))) D) (E (J 227 D) (E (J 271 D) (E (J 273 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 73 D) D))) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 87 D) (E (J 91 D) D))) D) D) (E (J 111 D) (E (J 117 D) D))) D) (E (J 141 D) (E (J 153 D) D))) (E (J 167 D) (E (J 185 D) D))) D) (E (J 295 D) (E (J 375 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 169 D) D)) D) (E (J 299 D) (E (J 379 D) D))) D) D) (E (P (P (P (P D D) (E (J 299 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk157 : (State.power 115 144 31 1 2).Closed :=
  checkCertificate_sound cert_chunk157 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk158 : Certificate := (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) (E (J 73 D) D))) D) (E (J 77 D) (E (J 79 D) D))) D) D) (E (J 87 D) (E (J 89 D) D))) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 109 D) (E (J 115 D) D))) D) D) (E (J 149 D) (E (J 159 D) D))) D) (E (J 209 D) (E (J 235 D) D))) (E (J 273 D) (E (J 325 D) D))) D) (E (J 923 D) (E (J 2693 D) (E (J 2839 D) D))))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 149 D) D)) D) (E (J 211 D) D)) (E (J 277 D) D)) D) (E (J 959 D) (E (J 3013 D) D)))) (E (J 35 (P (P (P (P D (E (J 211 D) D)) (E (J 277 D) D)) D) (E (J 959 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk158 : (State.power 115 144 29 2 2).Closed :=
  checkCertificate_sound cert_chunk158 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk159 : Certificate := (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (J 59 D) (E (J 61 D) D))) D) (E (P (P (P (P D D) D) (E (J 61 D) D)) D) D))) (E (P (P (P (P (P (P D (E (J 55 D) (E (J 55 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (J 71 D) (E (J 75 D) D))) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) (E (J 87 D) (E (J 93 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk159 : (State.search 2645 3318 37 3).Closed :=
  checkCertificate_sound cert_chunk159 _ (by decide +kernel)

end OddValuation17
