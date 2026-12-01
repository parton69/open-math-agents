import OddValuation17.Certificate100

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk808 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 127 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 285 D) (E (J 327 D) D))) D) (E (P (P (P (P (P D (E (J 187 D) D)) D) D) (E (J 335 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk808 : (State.search 25823 32832 43 3).Closed :=
  checkCertificate_sound cert_chunk808 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk809 : Certificate := (P (P (P (S (State.search 25823 32832 43 3) chunk808) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 417 D) (E (J 513 D) D))) D) (E (J 2189 D) D)) (E (J 43 (P (P (P (P (P D (E (J 239 D) D)) D) D) (E (J 551 D) D)) D)) D))) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 245 D) D)) D) D) (E (J 457 D) D)) D) D)) (E (J 49 (P (P (P (P D D) D) (E (J 679 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk809 : (State.search 25823 32832 37 3).Closed :=
  checkCertificate_sound cert_chunk809 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk810 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (P (P D (E (J 93 D) D)) D) D))) (E (P (P D D) (E (P (P (P D D) (E (J 95 D) D)) D) D)) D))) D) (S (State.power 833 1026 37 1 3) chunk807)) D) D) (E (P (P (S (State.search 25823 32832 37 3) chunk809) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 147 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) D) (E (J 205 D) D)) D) D) (E (J 401 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 721 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P D (E (J 277 D) D)) (E (J 327 D) D)) D) D) (E (J 849 D) D)) D)) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk810 : (State.search 833 1026 31 4).Closed :=
  checkCertificate_sound cert_chunk810 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk811 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 133 D) D)) D) D) (E (J 177 D) D)) D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 269 D) D)) D) D) (E (J 741 D) (E (J 1105 D) D))) D) (E (J 45 (P (P (P (P D (E (J 313 D) D)) D) D) (E (J 1219 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk811 : (State.search 24157 30780 43 3).Closed :=
  checkCertificate_sound cert_chunk811 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk812 : Certificate := (P (P (P (S (State.search 24157 30780 43 3) chunk811) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 153 D) D)) D) D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 4163 D) D))) (E (J 47 (P (P (P (P D D) (E (J 495 D) D)) D) D)) D))) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 255 D) D)) D) D) (E (J 405 D) D)) (E (J 521 D) D)) D) D) (E (J 32505 D) D))) (E (J 55 (P (P D (E (J 829 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk812 : (State.search 24157 30780 37 3).Closed :=
  checkCertificate_sound cert_chunk812 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk813 : Certificate := (E (P (P (P (S (State.search 24157 30780 37 3) chunk812) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 157 D) D)) D) D) (E (J 165 D) D)) D) (E (J 171 D) D)) D) D) D) D) D) D) (E (J 207 D) D)) D) (E (J 221 D) D)) (E (J 229 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 295 D) D)) D) D) D) (E (J 405 D) D)) D) D) (E (J 599 D) D)) D) (E (J 939 D) D)) D) D) (E (J 27177 D) D))) (E (J 77 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 157 D) D)) D) D) (E (J 221 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P D (E (J 199 D) D)) (E (J 225 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 5013 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P D D) (E (J 257 D) D)) (E (J 299 D) D)) D) D) (E (J 687 D) D)) D)) D)) D) (E (J 55 (P (P (P (P (P D D) D) (E (J 761 D) D)) (E (J 1303 D) D)) D)) D)) D) D) (E (J 79 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk813 : (State.power 833 1026 29 1 3).Closed :=
  checkCertificate_sound cert_chunk813 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk814 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 127 D) D)) D) D) (E (J 145 D) D)) (E (J 153 D) D)) D) (E (J 177 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 157 D) D)) (E (J 167 D) D)) D) (E (J 195 D) D)) D) D) (E (J 273 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk814 : (State.search 19159 24624 59 3).Closed :=
  checkCertificate_sound cert_chunk814 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk815 : Certificate := (P (P (P (P (P (P (S (State.search 19159 24624 59 3) chunk814) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) (E (J 183 D) D)) D) D) (E (J 225 D) D)) (E (J 247 D) D)) D) (E (J 309 D) D)) D) D) (E (J 561 D) D)) (E (J 809 D) D)) D) D) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 321 D) D)) D) D) (E (J 481 D) D)) (E (J 591 D) D)) D) (E (J 1157 D) D)) D)) (E (J 65 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk815 : (State.search 19159 24624 47 3).Closed :=
  checkCertificate_sound cert_chunk815 _ (by decide +kernel)

end OddValuation17
