import OddValuation17.Certificate095

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk768 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 187 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 221 D) D)) (E (J 243 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk768 : (State.search 31339 40432 67 3).Closed :=
  checkCertificate_sound cert_chunk768 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk769 : Certificate := (P (P (P (P (S (State.search 31339 40432 67 3) chunk768) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 213 D) D)) D) (E (J 245 D) D)) D) D) (E (J 327 D) D)) (E (J 373 D) D)) D) (E (J 541 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 171 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 241 D) D)) D) (E (J 283 D) D)) D) D) (E (J 397 D) D)) (E (J 469 D) D)) D) (E (J 767 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk769 : (State.search 31339 40432 59 3).Closed :=
  checkCertificate_sound cert_chunk769 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk770 : Certificate := (P (P (P (P (P (P (S (State.search 31339 40432 59 3) chunk769) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 327 D) D)) D) D) (E (J 443 D) D)) D) (E (J 605 D) D)) D) D) (E (J 1597 D) D)) (E (J 4073 D) D))) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) (E (J 233 D) D)) D) (E (J 247 D) D)) D) D) D) D) D) D) (E (J 327 D) D)) D) (E (J 365 D) D)) (E (J 389 D) D)) D) (E (J 453 D) D)) (E (J 495 D) D)) D) (E (J 619 D) D)) D) D) D) (E (J 1433 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk770 : (State.search 31339 40432 47 3).Closed :=
  checkCertificate_sound cert_chunk770 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk771 : Certificate := (P (P (P (S (State.search 31339 40432 47 3) chunk770) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 239 D) D)) D) D) (E (J 251 D) D)) D) (E (J 261 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 299 D) D)) (E (J 307 D) D)) D) D) D) D) (E (J 361 D) D)) (E (J 375 D) D)) D) D) (E (J 429 D) D)) D) (E (J 477 D) D)) D) D) D) D) D) D) (E (J 889 D) D)) D) (E (J 1247 D) D)) (E (J 1581 D) D)) D) (E (J 3671 D) D)) (E (J 12189 D) D))) (E (J 105 D) D))) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 307 D) D)) D) D) (E (J 327 D) D)) D) D) (E (J 349 D) D)) D) (E (J 369 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 449 D) D)) (E (J 467 D) D)) D) D) D) D) (E (J 603 D) D)) (E (J 643 D) D)) D) D) (E (J 819 D) D)) D) (E (J 1017 D) D)) D) D) D) D) D) D) (E (J 63789 D) D))) (E (J 119 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk771 : (State.search 31339 40432 41 3).Closed :=
  checkCertificate_sound cert_chunk771 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk772 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) D)) (E (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk772 : (State.search 26257 34048 83 3).Closed :=
  checkCertificate_sound cert_chunk772 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk773 : Certificate := (P (P (P (P (P (S (State.search 26257 34048 83 3) chunk772) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 303 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 151 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 325 D) D)) D) D) (E (J 441 D) D)) D) (E (J 603 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk773 : (State.search 26257 34048 73 3).Closed :=
  checkCertificate_sound cert_chunk773 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk774 : Certificate := (P (P (P (S (State.search 26257 34048 73 3) chunk773) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) (E (J 151 D) D)) D) D) (E (J 159 D) D)) D) (E (J 165 D) D)) D) D) D) D) D) D) (E (J 197 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 237 D) D)) (E (J 249 D) D)) D) (E (J 277 D) D)) D) D) D) (E (J 373 D) D)) D) D) (E (J 531 D) D)) D) (E (J 781 D) D)) D) D) (E (J 3975 D) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 257 D) D)) (E (J 267 D) D)) D) (E (J 297 D) D)) (E (J 315 D) D)) D) (E (J 361 D) D)) D) D) D) (E (J 539 D) D)) D) D) (E (J 949 D) D)) D) (E (J 2225 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk774 : (State.search 26257 34048 67 3).Closed :=
  checkCertificate_sound cert_chunk774 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk775 : Certificate := (P (P (P (P (S (State.search 26257 34048 67 3) chunk774) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 251 D) D)) D) (E (J 267 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 407 D) D)) (E (J 437 D) D)) D) (E (J 521 D) D)) (E (J 577 D) D)) D) (E (J 753 D) D)) D) D) D) (E (J 2441 D) D)) D)) D)) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 265 D) D)) D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) (E (J 525 D) D)) (E (J 577 D) D)) D) (E (J 727 D) D)) (E (J 845 D) D)) D) (E (J 1281 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk775 : (State.search 26257 34048 59 3).Closed :=
  checkCertificate_sound cert_chunk775 _ (by decide +kernel)

end OddValuation17
