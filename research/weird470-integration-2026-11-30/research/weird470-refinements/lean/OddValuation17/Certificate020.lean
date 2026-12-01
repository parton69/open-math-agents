import OddValuation17.Certificate019

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk160 : Certificate := (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 121 D) (E (J 129 D) D))) D) (E (J 159 D) (E (J 175 D) D))) (E (J 193 D) (E (J 219 D) D))) D) (E (J 387 (P D (E D D))) (E (J 537 D) (E (J 541 D) D)))) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) (E (J 191 D) D)) (E (J 241 D) D)) D) (E (J 637 D) (E (J 1169 D) D))) D)) (E (J 33 (P (P (P (P (P D (E (J 191 D) D)) (E (J 243 D) D)) D) (E (J 651 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk160 : (State.power 2645 3318 31 1 2).Closed :=
  checkCertificate_sound cert_chunk160 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk161 : Certificate := (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 95 D) D))) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) D) D) (E (J 165 D) (E (J 179 D) D))) D) (E (J 243 D) (E (J 279 D) D))) (E (J 333 D) (E (J 415 D) D))) D) (E (J 2373 D) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) (E (J 339 D) D)) (E (J 543 D) (E (J 791 D) D))) D)) (E (J 37 (P (P (P (P (P D (E (J 205 D) D)) D) (E (J 343 D) D)) (E (J 553 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk161 : (State.power 2645 3318 29 1 2).Closed :=
  checkCertificate_sound cert_chunk161 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk162 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) (E (J 105 D) D))) D) (E (P (P (P D (E (J 95 D) D)) (E (J 105 D) D)) D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 123 D) D)) D) (E (J 161 D) (E (J 177 D) D))) (E (J 197 D) (E (J 223 D) D))) D) (E (J 401 D) (E (J 559 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) (E (J 193 D) D)) (E (J 245 D) D)) D) (E (J 671 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk162 : (State.search 60835 76320 31 3).Closed :=
  checkCertificate_sound cert_chunk162 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk163 : Certificate := (E (P (P (P (S (State.search 60835 76320 31 3) chunk162) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 167 D) D)) D) (E (J 249 D) (E (J 285 D) D))) (E (J 343 D) (E (J 429 D) D))) D) (E (J 2919 D) D))) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) D) (E (J 347 D) D)) (E (J 567 D) D)) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 59 D) D)) D) D)) (E (P (P (P (P D D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 123 D) D)) D) (E (J 161 D) D)) (E (J 197 D) D)) D) (E (J 401 D) D)) D)) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) D) (E (J 167 D) D)) D) (E (J 249 D) D)) (E (J 343 D) D)) D) (E (J 2949 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk163 : (State.power 5 6 23 3 3).Closed :=
  checkCertificate_sound cert_chunk163 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk164 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 43 D) (E (J 45 D) (E (J 45 D) D)))) D) (E (P (P D (E (J 45 D) (E (J 45 D) D))) D) (E (P (P D (E (J 45 D) D)) D) D)))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D (E (J 45 D) D))) (E (J 45 D) (E (J 47 D) D))) D) (E (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) D))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 45 D) D)) D) D)) D) D) (E (P D D) D))))) (E (S (State.search 145 180 31 3) chunk154) (S (State.power 5 6 29 2 3) chunk155))) D) D) (E (P (P (P (P (P (P (S (State.search 115 144 37 3) chunk156) D) D) (S (State.power 115 144 31 1 2) chunk157)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) (E (J 71 D) (E (J 71 D) D)))) D) D) (E (J 79 D) (E (J 81 D) (E (J 81 D) D)))) (E (J 83 D) (E (J 85 D) (E (J 85 D) D)))) D) D) (E (J 97 D) (E (J 101 D) (E (J 101 D) D)))) D) D) (E (J 127 D) (E (J 135 D) (E (J 135 D) D)))) D) (E (J 169 D) (E (J 185 D) (E (J 185 D) D)))) (E (J 207 D) (E (J 237 D) (E (J 237 D) D)))) D) (E (J 447 D) (E (J 657 D) (E (J 665 D) D)))) D)) (S (State.power 115 144 29 2 2) chunk158))) D) D) (E (P (P (P (P (P (P (S (State.search 2645 3318 37 3) chunk159) D) D) (S (State.power 2645 3318 31 1 2) chunk160)) (S (State.power 2645 3318 29 1 2) chunk161)) D) D) (S (State.power 5 6 23 3 3) chunk163))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk164 : (State.search 5 6 23 4).Closed :=
  checkCertificate_sound cert_chunk164 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk165 : Certificate := (P (P (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) D) (E (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) (E (J 63 D) D)))) D) D) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) D) D) (E (P (P (P (P (P (P D (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) (E (J 69 D) D)))) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) D) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) D) D) (E (J 99 D) (E (J 103 D) (E (J 103 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) (E (J 71 D) D))) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk165 : (State.search 95 120 43 3).Closed :=
  checkCertificate_sound cert_chunk165 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk166 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 73 D) (E (J 73 D) D)))) (E (J 75 D) (E (J 77 D) (E (J 77 D) D)))) D) D) (E (J 89 D) (E (J 91 D) (E (J 91 D) D)))) D) D) (E (J 111 D) (E (J 117 D) (E (J 117 D) D)))) D) (E (J 143 D) (E (J 155 D) (E (J 155 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 119 D) (E (J 127 D) D))) D) (E (J 155 D) (E (J 169 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 157 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk166 : (State.power 95 120 41 1 2).Closed :=
  checkCertificate_sound cert_chunk166 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk167 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) (E (J 75 D) D)))) D) (E (J 79 D) (E (J 81 D) (E (J 81 D) D)))) D) D) (E (J 89 D) (E (J 91 D) (E (J 91 D) D)))) (E (J 93 D) (E (J 97 D) (E (J 97 D) D)))) D) D) (E (J 115 D) (E (J 119 D) (E (J 119 D) D)))) D) D) (E (J 157 D) (E (J 169 D) (E (J 169 D) D)))) D) (E (J 227 D) (E (J 257 D) (E (J 257 D) D)))) (E (J 303 D) (E (J 367 D) (E (J 369 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 79 D) D))) D) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 125 D) (E (J 131 D) D))) D) D) (E (J 177 D) (E (J 193 D) D))) D) (E (J 269 D) (E (J 315 D) D))) (E (J 385 D) (E (J 497 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) (E (J 271 D) D)) (E (J 389 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk167 : (State.power 95 120 37 1 2).Closed :=
  checkCertificate_sound cert_chunk167 _ (by decide +kernel)

end OddValuation17
