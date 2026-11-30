import OddValuation17.Certificate172

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1384 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 125 D) D)) (E (J 133 D) D)) D) D) (E (J 179 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 133 D) D)) D) D) (E (J 165 D) D)) (E (J 181 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 791 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1384 : (State.search 99671 127008 43 3).Closed :=
  checkCertificate_sound cert_chunk1384 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1385 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 183 D) D)) (E (J 205 D) D)) D) D) (E (J 333 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1385 : (State.search 89947 114912 47 3).Closed :=
  checkCertificate_sound cert_chunk1385 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1386 : Certificate := (P (P (P (P (S (State.search 89947 114912 47 3) chunk1385) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 173 D) D)) D) (E (J 203 D) D)) D) D) (E (J 287 D) D)) (E (J 339 D) D)) D) D) (E (J 947 D) D)) D)) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 215 D) D)) D) (E (J 261 D) D)) D) D) (E (J 421 D) D)) (E (J 545 D) D)) D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1386 : (State.search 89947 114912 39 3).Closed :=
  checkCertificate_sound cert_chunk1386 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1387 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1387 : (State.search 75361 96768 59 3).Closed :=
  checkCertificate_sound cert_chunk1387 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1388 : Certificate := (P (P (P (P (P (P (S (State.search 75361 96768 59 3) chunk1387) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 187 D) D)) (E (J 201 D) D)) D) (E (J 241 D) D)) D) D) (E (J 369 D) D)) (E (J 463 D) D)) D) D) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) D) D) D) (E (J 183 D) D)) D) D) (E (J 215 D) D)) D) (E (J 249 D) D)) D) D) (E (J 333 D) D)) (E (J 381 D) D)) D) (E (J 559 D) D)) D) D) (E (J 2927 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1388 : (State.search 75361 96768 47 3).Closed :=
  checkCertificate_sound cert_chunk1388 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1389 : Certificate := (P (P (P (S (State.search 75361 96768 47 3) chunk1388) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) (E (J 207 D) D)) D) (E (J 227 D) D)) D) D) D) (E (J 285 D) D)) D) D) (E (J 371 D) D)) D) (E (J 479 D) D)) D) D) (E (J 943 D) D)) (E (J 1471 D) D)) D)) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 211 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 257 D) D)) (E (J 269 D) D)) D) (E (J 303 D) D)) D) D) D) (E (J 419 D) D)) D) D) (E (J 631 D) D)) D) (E (J 1021 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1389 : (State.search 75361 96768 41 3).Closed :=
  checkCertificate_sound cert_chunk1389 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1390 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 177 D) D)) (E (J 189 D) D)) D) (E (J 225 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1390 : (State.search 70499 90720 61 3).Closed :=
  checkCertificate_sound cert_chunk1390 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1391 : Certificate := (P (P (P (P (S (State.search 70499 90720 61 3) chunk1390) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 257 D) D)) D) D) (E (J 411 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 207 D) D)) D) (E (J 235 D) D)) D) D) (E (J 311 D) D)) (E (J 353 D) D)) D) (E (J 501 D) D)) D) D) (E (J 1817 D) D)) (E (J 284559 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1391 : (State.search 70499 90720 53 3).Closed :=
  checkCertificate_sound cert_chunk1391 _ (by decide +kernel)

end OddValuation17
