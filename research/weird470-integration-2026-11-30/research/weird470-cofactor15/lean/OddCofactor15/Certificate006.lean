import OddCofactor15.Certificate005
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk48 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) (E (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P D (E D D)) D) D))))) (E (S (State.search 11 12 13 4) chunk1) (E (S (State.search 121 133 13 4) chunk3) (E (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) D))) D) (E (P (P D (E (J 25 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D))) D) (S (State.power 1331 1464 13 1 3) chunk4)) (E (P (P (P D (E (P D (E (P (P D (E D D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) (E (J 53 D) D)) D) (E (J 101 D) D)) D)) D) D)) D))))) D) (E (P (P (S (State.search 7 8 13 4) chunk15) (S (State.power 7 8 11 1 3) chunk24)) D) (E (P (S (State.search 49 57 11 4) chunk38) D) (E (P (P (P (P (P (S (State.search 343 400 19 4) chunk39) (E (S (State.search 5831 7200 19 3) chunk40) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 77 D) D)) D) D) (E (J 127 D) D)) D)) D) D) (E (J 31 (P (P (P (P D D) (E (J 233 D) D)) D) D)) D)) D) (E (J 43 D) D)) D))) D) (S (State.power 343 400 13 1 3) chunk42)) (E (J 19 (P (P (P (P (S (State.search 3773 4800 29 3) chunk44) D) D) (E (J 227 D) (E (J 389 D) D))) D)) (E (J 23 (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) (E (J 181 D) D)) D) D)) (E (J 25 D) D)))) D) (S (State.power 1 1 7 4 4) chunk47)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk48 : (State.search 1 1 7 5).Closed :=
  checkCertificate_sound cert_chunk48 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk49 : Certificate := (E (P (P (P (P (P D D) (E (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 47 D) (E (J 49 D) D))) D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 67 D) D))) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 83 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P D (E (P D D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk49 : (State.power 5 6 29 1 3).Closed :=
  checkCertificate_sound cert_chunk49 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk50 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (P (P (P D D) (E (J 55 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 57 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 57 D) (E (J 57 (P D (E D D))) D))) D) D) (E (J 65 D) (E (J 67 D) D))) D) (E (J 75 D) (E (J 79 D) D))) (E (J 83 D) (E (J 87 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 99 D) (E (J 105 D) D))) D) (E (J 123 D) (E (J 133 D) D))) (E (J 143 D) (E (J 157 D) D))) D) (E (J 227 D) (E (J 271 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 295 D) D)) D) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk50 : (State.search 115 144 31 3).Closed :=
  checkCertificate_sound cert_chunk50 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk51 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 121 D) D)) D) (E (J 159 D) D)) (E (J 193 D) D)) D) (E (J 387 D) D)) D)) (E (J 33 (P (P D (E (J 637 D) D)) D)) D))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2373 D) D))) (E (J 37 (P D D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk51 : (State.search 2645 3318 29 3).Closed :=
  checkCertificate_sound cert_chunk51 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk52 : Certificate := (E (P (P (P (S (State.search 115 144 31 3) chunk50) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) (E (J 71 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 97 D) (E (J 101 D) D))) D) D) (E (J 127 D) (E (J 135 D) D))) D) (E (J 169 D) (E (J 185 D) D))) (E (J 207 D) (E (J 237 D) D))) D) (E (J 447 D) (E (J 657 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 149 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) (E (J 923 D) D))) (E (J 35 (P D (E (J 959 D) D))) D)))) D) D) (E (P (P (S (State.search 2645 3318 29 3) chunk51) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 33 (P (P (P (P D (E (J 197 D) D)) D) (E (J 401 D) D)) D)) D)) (E (J 35 (P (P (P (P D (E (J 249 D) D)) (E (J 343 D) D)) D) (E (J 2919 D) D))) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk52 : (State.power 5 6 23 1 3).Closed :=
  checkCertificate_sound cert_chunk52 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk53 : Certificate := (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 73 D) D))) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 111 D) (E (J 117 D) D))) D) (E (J 143 D) (E (J 155 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 155 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk53 : (State.search 95 120 41 3).Closed :=
  checkCertificate_sound cert_chunk53 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk54 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) (E (J 97 D) D))) D) (E (J 103 D) (E (J 103 D) D))) D) D) (E (J 115 D) (E (J 117 D) D))) (E (J 119 D) (E (J 123 D) D))) D) (E (J 133 D) (E (J 137 D) D))) D) D) (E (J 165 D) (E (J 173 D) D))) (E (J 181 D) (E (J 191 D) D))) D) D) (E (J 275 D) (E (J 305 D) D))) D) D) (E (J 789 D) (E (J 1217 D) D))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 153 D) D)) D) D) (E (J 197 D) D)) (E (J 221 D) D)) D) D) (E (J 381 D) D)) D) D) (E (J 3881 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk54 : (State.power 95 120 31 1 2).Closed :=
  checkCertificate_sound cert_chunk54 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk55 : Certificate := (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 121 D) (E (J 123 D) D))) D) (E (J 131 D) (E (J 135 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 161 D) (E (J 167 D) D))) D) (E (J 187 D) (E (J 195 D) D))) D) D) (E (J 255 D) (E (J 275 D) D))) (E (J 297 D) (E (J 325 D) D))) D) D) (E (J 679 D) (E (J 889 D) D))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) D)) (E (J 199 D) D)) D) (E (J 237 D) D)) D) D) (E (J 363 D) D)) (E (J 453 D) D)) D) D) (E (J 3077 D) D))) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk55 : (State.power 95 120 29 1 2).Closed :=
  checkCertificate_sound cert_chunk55 _ (by decide +kernel)

end OddCofactor15
