import OddValuation17.Certificate181

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1456 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) (E (J 285 D) D)) (E (J 319 D) D)) D) (E (J 433 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1456 : (State.search 128639 165888 61 3).Closed :=
  checkCertificate_sound cert_chunk1456 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1457 : Certificate := (P (P (P (P (P (P (S (State.search 2737 3456 59 4) chunk1454) D) D) (E (P (P (P (S (State.search 145061 186624 61 3) chunk1455) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 187 D) D)) (E (J 201 D) D)) D) (E (J 243 D) D)) D) D) (E (J 373 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (S (State.search 128639 165888 61 3) chunk1456) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) D) D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 249 D) D)) D) D) (E (J 337 D) D)) (E (J 387 D) D)) D) (E (J 569 D) D)) D) D) (E (J 3209 D) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) (E (J 207 D) D)) D) (E (J 225 D) D)) D) D) D) (E (J 285 D) D)) D) D) (E (J 369 D) D)) D) (E (J 473 D) D)) D) D) (E (J 925 D) D)) (E (J 1427 D) D)) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1457 : (State.search 2737 3456 47 4).Closed :=
  checkCertificate_sound cert_chunk1457 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1458 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 121 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 129 D) D)) D) D) (E (J 145 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 149 D) D)) D) D) (E (J 171 D) D)) D) (E (J 189 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 205 D) D)) D) D) (E (J 259 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) D) D) D) (E (J 183 D) D)) D) D) (E (J 215 D) D)) D) (E (J 247 D) D)) D) D) (E (J 331 D) D)) (E (J 379 D) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1458 : (State.search 117691 152064 63 3).Closed :=
  checkCertificate_sound cert_chunk1458 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1459 : Certificate := (P (P (P (P (P (S (State.search 117691 152064 63 3) chunk1458) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 383 D) D)) D) D) (E (J 633 D) D)) (E (J 835 D) D)) D) (E (J 2721 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) D) (E (J 227 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 375 D) D)) D) (E (J 485 D) D)) D) D) (E (J 971 D) D)) (E (J 1539 D) D)) D)) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 323 D) D)) (E (J 345 D) D)) D) (E (J 401 D) D)) D) D) D) (E (J 633 D) D)) D) D) (E (J 1291 D) D)) D) (E (J 5805 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1459 : (State.search 117691 152064 53 3).Closed :=
  checkCertificate_sound cert_chunk1459 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1460 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 139 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) D) D) (E (J 173 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 241 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) (E (J 265 D) D)) D) D) (E (J 365 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 339 D) D)) D) D) (E (J 521 D) D)) (E (J 651 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1460 : (State.search 112217 145152 67 3).Closed :=
  checkCertificate_sound cert_chunk1460 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1461 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (S (State.search 112217 145152 67 3) chunk1460) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 237 D) D)) D) (E (J 261 D) D)) D) D) D) (E (J 345 D) D)) D) D) (E (J 477 D) D)) D) (E (J 669 D) D)) D) D) (E (J 2131 D) D)) (E (J 11319 D) D))) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 259 D) D)) (E (J 271 D) D)) D) (E (J 305 D) D)) D) D) D) (E (J 425 D) D)) D) D) (E (J 643 D) D)) D) (E (J 1053 D) D)) D) D)) D)) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P D (E (J 427 D) D)) D) (E (J 505 D) D)) (E (J 557 D) D)) D) (E (J 721 D) D)) D) D) D) (E (J 2129 D) D)) D)) D)) D) D) (E (J 107 (P (P D D) (E (J 6701 D) D))) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1461 : (State.search 112217 145152 45 3).Closed :=
  checkCertificate_sound cert_chunk1461 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1462 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 217 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 255 D) D)) D) D) D) (E (J 335 D) D)) D) D) (E (J 457 D) D)) D) (E (J 633 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 255 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 383 D) D)) D) D) (E (J 555 D) D)) D) (E (J 833 D) D)) D) D) (E (J 5795 D) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 303 D) D)) (E (J 323 D) D)) D) (E (J 371 D) D)) D) D) D) (E (J 563 D) D)) D) D) (E (J 1027 D) D)) D) (E (J 2699 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1462 : (State.search 101269 131328 67 3).Closed :=
  checkCertificate_sound cert_chunk1462 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1463 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 2737 3456 47 4) chunk1457) D) (E (P (P (P (P (S (State.search 117691 152064 53 3) chunk1459) D) D) (E (J 95 (P (P (P (P (P (P (P D (E (J 795 D) D)) (E (J 919 D) D)) D) (E (J 1373 D) D)) (E (J 1861 D) D)) D) (E (J 7505 D) D))) D)) D) D)) (E (P (S (State.search 112217 145152 45 3) chunk1461) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 101269 131328 67 3) chunk1462) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P D D) (E (J 543 D) D)) (E (J 605 D) D)) D) (E (J 801 D) D)) D) D) D) (E (J 3025 D) D)) D)) D)) (E (J 89 (P (P (P (P (P (P (P (P (P D (E (J 603 D) D)) D) (E (J 771 D) D)) (E (J 905 D) D)) D) (E (J 1427 D) D)) D) D) D)) D)) D) D) (E (J 109 (P D D)) D)) D) D) (E (J 147 D) D)) D) (E (J 207 D) D)) (E (J 271 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 797 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P D (E (J 1169 D) D)) D) (E (J 2215 D) D)) D) D)) D)) D) (E (J 97 (P (P (P D (E (J 2255 D) D)) (E (J 3953 D) D)) D)) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 611 D) D)) D)) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1463 : (State.search 2737 3456 31 4).Closed :=
  checkCertificate_sound cert_chunk1463 _ (by decide +kernel)

end OddValuation17
