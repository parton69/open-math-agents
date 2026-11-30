import OddValuation17.Certificate085

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk688 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 75 D) (E (J 77 D) D))) (E (J 77 D) (E (J 79 D) D))) D) (E (J 83 D) (E (J 85 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 79 D) (E (J 79 D) D))) (E (J 81 D) (E (J 83 D) D))) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) (E (J 85 D) D))) D) D) (E (J 93 D) (E (J 95 D) D))) (E (J 95 D) (E (J 97 D) D))) D) (E (J 105 D) (E (J 107 D) D))) D) D) (E (J 123 D) (E (J 127 D) D))) (E (J 133 D) (E (J 137 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk688 : (State.search 3157 4032 53 3).Closed :=
  checkCertificate_sound cert_chunk688 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk689 : Certificate := (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) (E (J 125 D) D))) D) (E (J 133 D) (E (J 137 D) D))) D) D) (E (J 155 D) (E (J 159 D) D))) (E (J 165 D) (E (J 169 D) D))) D) (E (J 191 D) (E (J 199 D) D))) D) D) (E (J 263 D) (E (J 283 D) D))) (E (J 307 D) (E (J 337 D) D))) D) D) (E (J 735 D) (E (J 989 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 211 D) D)) D) D) (E (J 305 D) D)) (E (J 367 D) D)) D) D) (E (J 1201 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk689 : (State.power 3157 4032 43 1 2).Closed :=
  checkCertificate_sound cert_chunk689 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk690 : Certificate := (P (P (P (P (P (S (State.search 3157 4032 53 3) chunk688) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) (E (J 101 D) D))) D) (E (J 105 D) (E (J 107 D) D))) D) D) (E (J 119 D) (E (J 121 D) D))) (E (J 125 D) (E (J 127 D) D))) D) (E (J 139 D) (E (J 143 D) D))) D) D) (E (J 175 D) (E (J 183 D) D))) (E (J 193 D) (E (J 203 D) D))) D) D) (E (J 303 D) (E (J 339 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 (P D D)) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 149 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 349 D) D)) D) D) D))) D) (S (State.power 3157 4032 43 1 2) chunk689))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk690 : (State.search 3157 4032 43 3).Closed :=
  checkCertificate_sound cert_chunk690 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk691 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 73 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) (E (J 367 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk691 : (State.search 129437 165408 47 3).Closed :=
  checkCertificate_sound cert_chunk691 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk692 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) (E (J 77 D) (E (J 79 D) D))) (E (P (P D D) (E (J 79 D) D)) D))) D) (E (P (P (P (P (P D D) D) (E (J 83 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) (E (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 93 D) (E (J 95 D) D))) (E (J 97 D) (E (J 99 D) D))) D) (E (J 105 D) (E (J 109 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) (E (J 103 D) (E (J 105 D) D))) D) (E (J 113 D) (E (J 115 D) D))) D) D) (E (J 135 D) (E (J 139 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 117 D) D)) D) D) (E (J 139 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk692 : (State.search 2849 3648 59 3).Closed :=
  checkCertificate_sound cert_chunk692 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk693 : Certificate := (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) (E (J 137 D) D))) D) (E (J 145 D) (E (J 149 D) D))) D) D) (E (J 171 D) (E (J 177 D) D))) (E (J 183 D) (E (J 191 D) D))) D) (E (J 217 D) (E (J 227 D) D))) D) D) (E (J 317 D) (E (J 345 D) D))) (E (J 383 D) (E (J 429 D) D))) D) D) (E (J 1377 D) (E (J 2657 D) D)))) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 143 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) D)) (E (J 199 D) D)) D) (E (J 239 D) D)) D) D) (E (J 367 D) D)) (E (J 461 D) D)) D) D) (E (J 3541 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk693 : (State.power 2849 3648 47 1 2).Closed :=
  checkCertificate_sound cert_chunk693 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk694 : Certificate := (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) (E (J 185 D) D))) D) (E (J 203 D) (E (J 211 D) D))) D) D) (E (J 257 D) (E (J 271 D) D))) (E (J 285 D) (E (J 303 D) D))) D) (E (J 375 D) (E (J 409 D) D))) D) D) (E (J 819 D) (E (J 1045 D) D))) (E (J 1483 D) (E (J 2551 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) (E (J 299 D) D)) (E (J 337 D) D)) D) (E (J 467 D) D)) D) D) (E (J 1443 D) D)) (E (J 6847 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk694 : (State.power 2849 3648 43 1 2).Closed :=
  checkCertificate_sound cert_chunk694 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk695 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) (E (J 197 D) D))) D) D) (E (J 227 D) (E (J 235 D) D))) D) (E (J 263 D) (E (J 275 D) D))) D) D) (E (J 361 D) (E (J 387 D) D))) (E (J 419 D) (E (J 455 D) D))) D) (E (J 641 D) (E (J 747 D) D))) D) D) (E (J 8849 D) D))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 143 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 215 D) D)) D) D) (E (J 261 D) D)) D) (E (J 311 D) D)) D) D) (E (J 457 D) D)) (E (J 553 D) D)) D) (E (J 1023 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk695 : (State.power 2849 3648 41 1 2).Closed :=
  checkCertificate_sound cert_chunk695 _ (by decide +kernel)

end OddValuation17
