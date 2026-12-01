import OddValuation17.Certificate177

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1424 : Certificate := (P (P (P (P (P (S (State.search 119567 153600 47 3) chunk1423) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 229 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 327 D) D)) D) D) (E (J 445 D) D)) D) (E (J 609 D) D)) D) D) (E (J 1633 D) D)) (E (J 4321 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 233 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 289 D) D)) (E (J 307 D) D)) D) (E (J 349 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 881 D) D)) D) (E (J 1883 D) D)) D)) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 579 D) D)) D) (E (J 711 D) D)) (E (J 809 D) D)) D) (E (J 1139 D) D)) (E (J 1455 D) D)) D) (E (J 3541 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1424 : (State.search 119567 153600 37 3).Closed :=
  checkCertificate_sound cert_chunk1424 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1425 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 173 D) D)) D) D) (E (J 233 D) D)) (E (J 267 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1425 : (State.search 143773 184320 53 3).Closed :=
  checkCertificate_sound cert_chunk1425 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1426 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 145 D) D)) (E (J 153 D) D)) D) (E (J 175 D) D)) D) D) (E (J 235 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1426 : (State.search 131537 168960 59 3).Closed :=
  checkCertificate_sound cert_chunk1426 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1427 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) D)) D) D) D)) D) D) (E (P (P (S (State.search 143773 184320 53 3) chunk1425) D) D) D)) D) (E (P (P (P (P (P (P (P (S (State.search 131537 168960 59 3) chunk1426) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 151 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 215 D) D)) D) (E (J 263 D) D)) D) D) (E (J 425 D) D)) (E (J 553 D) D)) D) D) D)) D) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 233 D) D)) D) (E (J 271 D) D)) D) D) (E (J 377 D) D)) (E (J 441 D) D)) D) (E (J 695 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1427 : (State.search 3059 3840 43 4).Closed :=
  checkCertificate_sound cert_chunk1427 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1428 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 157 D) D)) (E (J 167 D) D)) D) (E (J 195 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1428 : (State.search 125419 161280 61 3).Closed :=
  checkCertificate_sound cert_chunk1428 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1429 : Certificate := (P (P (P (P (P (P (P (S (State.search 125419 161280 61 3) chunk1428) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) (E (J 185 D) D)) D) (E (J 217 D) D)) D) D) (E (J 319 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 255 D) D)) (E (J 283 D) D)) D) (E (J 371 D) D)) D) D) (E (J 801 D) D)) (E (J 1427 D) D)) D)) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) (E (J 649 D) D)) (E (J 861 D) D)) D) (E (J 3013 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1429 : (State.search 125419 161280 47 3).Closed :=
  checkCertificate_sound cert_chunk1429 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1430 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 95 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 191 D) D)) (E (J 207 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1430 : (State.search 113183 145920 67 3).Closed :=
  checkCertificate_sound cert_chunk1430 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1431 : Certificate := (P (P (P (P (P (P (P (S (State.search 113183 145920 67 3) chunk1430) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) (E (J 209 D) D)) D) D) (E (J 265 D) D)) (E (J 295 D) D)) D) (E (J 391 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 205 D) D)) D) (E (J 235 D) D)) D) D) (E (J 311 D) D)) (E (J 353 D) D)) D) (E (J 497 D) D)) D) D) (E (J 1779 D) D)) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 213 D) D)) D) D) D) (E (J 265 D) D)) D) D) (E (J 337 D) D)) D) (E (J 423 D) D)) D) D) (E (J 751 D) D)) (E (J 1051 D) D)) D) (E (J 8175 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1431 : (State.search 113183 145920 53 3).Closed :=
  checkCertificate_sound cert_chunk1431 _ (by decide +kernel)

end OddValuation17
